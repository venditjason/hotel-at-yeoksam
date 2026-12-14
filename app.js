/* world: ONE continuous 3D world behind the whole presentation.
   Seoul (Han river, metro) → Gangnam → the block → the dig → the frame → the facade → section → floors → one room.
   Units: metres. World frame = building frame: +X along 논현로105길 (east-ish), +Y up, −Z = plan north.
   Plan (x, y) of the drawings maps to world (x, −y). */
(function () {
  'use strict';
  var T = window.THREE, V3 = T.Vector3, DEG = Math.PI / 180;
  var W = window.World = { ready: false };
  var PAPER = new T.Color(0xf2f0eb), DUSK = new T.Color(0x12161f), INK = 0x16181d, BRICK = 0xc9452c;
  var renderer, scene, cam, hemi, sun, amb;

  /* ------------------------------------------------------------------ state */
  var DEF = {
    tx: 7, ty: 5, tz: -7, lr: Math.log(90), az: -32, el: 24, fov: 30, shx: 0, shy: 0,
    ctx: 1, rise: 1, rail: 0, rings: 0, st: 0, rlab: 0, water: 1,
    parcel: 0, pfill: 0, dims: 0, sdims: 0, dig: 0, frame: 0, skin: 1, roof: 1, cut: 80, fcut: 99, xsec: 0, sun: 0,
    explode: 0, inside: 0, f0: 1, f1: 1, f2: 1, f3: 1, f4: 1, f5: 1, f6: 1, f7: 1, f8: 1, zones: 0,
    path: 0, path2: 0, dev: 0, night: 0, spin: 0, tags: 0, ftag: 0, pin: 0, people: 0, glow: 0, show: 0, xc: 12.5, b1s: 0, hdims: 0, zt: 0, focus: -1, rdim: 0, cdim: 0
  };
  var S = W.S = {}; for (var k in DEF) S[k] = DEF[k];
  W.DEF = DEF;
  var drift = 0;

  /* ------------------------------------------------------------------ helpers */
  function ss(a, b, x) { var t = Math.max(0, Math.min(1, (x - a) / (b - a))); return t * t * (3 - 2 * t); }
  function cl(x) { return Math.max(0, Math.min(1, x)); }
  function col(h) { var c = new T.Color(h); return [c.r, c.g, c.b]; }

  /* a mesh builder: triangles with normals + vertex colours, and an edge list */
  function MB() { this.p = []; this.n = []; this.c = []; this.e = []; }
  MB.prototype.quad = function (a, b, c, d, n, cc) {
    var P = this.p, N = this.n, C = this.c;
    [a, b, c, a, c, d].forEach(function (v) { P.push(v[0], v[1], v[2]); N.push(n[0], n[1], n[2]); C.push(cc[0], cc[1], cc[2]); });
  };
  // world-space box
  MB.prototype.wbox = function (x0, y0, z0, x1, y1, z1, hex, o) {
    o = o || {}; var cc = typeof hex === 'number' || typeof hex === 'string' ? col(hex) : hex;
    var top = o.top ? (typeof o.top === 'object' ? o.top : col(o.top)) : cc, sh = o.flat ? cc : cc;
    if (x1 < x0) { var t = x0; x0 = x1; x1 = t; } if (z1 < z0) { t = z0; z0 = z1; z1 = t; }
    var A = [x0, y0, z0], B = [x1, y0, z0], C = [x1, y0, z1], D = [x0, y0, z1], E = [x0, y1, z0], F = [x1, y1, z0], G = [x1, y1, z1], H = [x0, y1, z1];
    this.quad(E, H, G, F, [0, 1, 0], top);
    if (!o.nobot) this.quad(A, B, C, D, [0, -1, 0], cc);
    this.quad(D, C, G, H, [0, 0, 1], sh); this.quad(B, A, E, F, [0, 0, -1], sh);
    this.quad(C, B, F, G, [1, 0, 0], sh); this.quad(A, D, H, E, [-1, 0, 0], sh);
    if (o.edge !== false) {
      var e = this.e, L = function (p, q) { e.push(p[0], p[1], p[2], q[0], q[1], q[2]); };
      L(E, F); L(F, G); L(G, H); L(H, E); if (!o.topOnly) { L(A, B); L(B, C); L(C, D); L(D, A); L(A, E); L(B, F); L(C, G); L(D, H); }
    }
  };
  // plan-space box: plan x0..x1, y0..y1 (north +), height zb..zt above datum
  MB.prototype.box = function (x0, y0, x1, y1, zb, zt, hex, o) { this.wbox(x0, zb, -y1, x1, zt, -y0, hex, o); };
  MB.prototype.rect = function (x, y, w, d, zb, h, hex, o) { this.box(x, y, x + w, y + d, zb, zb + h, hex, o); };
  // cylinder (plan centre)
  MB.prototype.cyl = function (cx, cy, r, zb, zt, hex, seg) {
    seg = seg || 14; var cc = col(hex), z = -cy, e = this.e;
    for (var i = 0; i < seg; i++) {
      var a0 = i / seg * 6.2832, a1 = (i + 1) / seg * 6.2832, x0 = cx + Math.cos(a0) * r, z0 = z + Math.sin(a0) * r, x1 = cx + Math.cos(a1) * r, z1 = z + Math.sin(a1) * r, am = (a0 + a1) / 2;
      this.quad([x0, zb, z0], [x0, zt, z0], [x1, zt, z1], [x1, zb, z1], [Math.cos(am), 0, Math.sin(am)], cc);
      this.p.push(cx, zt, z, x1, zt, z1, x0, zt, z0); this.n.push(0, 1, 0, 0, 1, 0, 0, 1, 0); this.c.push(cc[0], cc[1], cc[2], cc[0], cc[1], cc[2], cc[0], cc[1], cc[2]);
      e.push(x0, zt, z0, x1, zt, z1);
    }
  };
  // any BufferGeometry, coloured
  MB.prototype.geo = function (g, hex, edgeAngle) {
    var gg = g.index ? g.toNonIndexed() : g; gg.computeVertexNormals();
    var p = gg.attributes.position.array, n = gg.attributes.normal.array, cc = col(hex);
    for (var i = 0; i < p.length; i += 3) { this.p.push(p[i], p[i + 1], p[i + 2]); this.n.push(n[i], n[i + 1], n[i + 2]); this.c.push(cc[0], cc[1], cc[2]); }
    if (edgeAngle !== false) { var eg = new T.EdgesGeometry(g, edgeAngle || 25).attributes.position.array; for (var j = 0; j < eg.length; j++) this.e.push(eg[j]); }
  };
  MB.prototype.mesh = function (mat) {
    var g = new T.BufferGeometry();
    g.setAttribute('position', new T.Float32BufferAttribute(this.p, 3));
    g.setAttribute('normal', new T.Float32BufferAttribute(this.n, 3));
    g.setAttribute('color', new T.Float32BufferAttribute(this.c, 3));
    var m = new T.Mesh(g, mat); m.castShadow = true; m.receiveShadow = true; return m;
  };
  MB.prototype.lines = function (mat) { var g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(this.e, 3)); return new T.LineSegments(g, mat); };

  function segGeo(arr) { var g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(arr, 3)); return g; }
  function lineMat(c, op) { return new T.LineBasicMaterial({ color: c, transparent: true, opacity: op, depthWrite: false }); }

  /* materials whose back faces show as the cut ("poché") and whose cut height is per floor */
  var CUT = new T.Color(0x2a2c31);
  function pocheMat(o) {
    var m = new T.MeshLambertMaterial(Object.assign({ vertexColors: true, side: T.DoubleSide, shadowSide: T.BackSide, transparent: true, opacity: 1, polygonOffset: true, polygonOffsetFactor: 1, polygonOffsetUnits: 1 }, o || {}));
    m.onBeforeCompile = function (sh) {
      sh.uniforms.uCut = { value: CUT };
      sh.fragmentShader = 'uniform vec3 uCut;\n' + sh.fragmentShader.replace('#include <dithering_fragment>', '#include <dithering_fragment>\n if (!gl_FrontFacing) gl_FragColor.rgb = uCut;');
    };
    return m;
  }

  /* ghost fades without broken faces: while a mesh is part-transparent, a depth-only twin draws first,
     so only the nearest surface is blended (no back faces or inner walls showing through in random order) */
  var ghosts = [];
  function ghost(mesh, extra) {
    var m = mesh.material;
    var pm = new T.MeshBasicMaterial({ colorWrite: false, depthWrite: true, transparent: true, side: m.side, clippingPlanes: m.clippingPlanes,
      polygonOffset: m.polygonOffset, polygonOffsetFactor: m.polygonOffsetFactor, polygonOffsetUnits: m.polygonOffsetUnits });
    if (extra) extra(pm);
    var pre = new T.Mesh(mesh.geometry, pm); pre.renderOrder = 1; pre.castShadow = pre.receiveShadow = false; pre.frustumCulled = mesh.frustumCulled; pre.visible = false;
    mesh.renderOrder = 2; mesh.add(pre); ghosts.push({ m: mesh, pre: pre });
    return pre;
  }
  function ghostTick() {
    for (var i = 0; i < ghosts.length; i++) {
      var gh = ghosts[i], op = gh.m.material.opacity, part = op > .004 && op < .996;
      gh.pre.visible = part; gh.m.material.depthWrite = !part;
    }
  }

  /* image-based light: a soft overcast sky with a warm horizon, prefiltered once (PMREM) */
  var ENV = null;
  function makeEnv() {
    var es = new T.Scene();
    var sky = new T.Mesh(new T.SphereGeometry(50, 48, 24), new T.ShaderMaterial({ side: T.BackSide, depthWrite: false,
      vertexShader: 'varying vec3 vP; void main(){ vP = normalize(position); gl_Position = projectionMatrix * modelViewMatrix * vec4(position,1.); }',
      fragmentShader: 'varying vec3 vP; void main(){ float y = vP.y; vec3 top = vec3(.62,.70,.80), hor = vec3(1.0,.96,.90), gnd = vec3(.42,.40,.37);' +
        ' vec3 c = y > 0. ? mix(hor, top, pow(y, .55)) : mix(hor, gnd, pow(-y, .35)); gl_FragColor = vec4(c, 1.); }' }));
    es.add(sky);
    // two soft key panels: the sun side and a cooler fill, for readable highlights on glass and metal
    [[-30, 34, 30, 2.6, 0xfff2df], [36, 18, -26, 1.1, 0xdfe8f2]].forEach(function (k) {
      var pm = new T.Mesh(new T.PlaneGeometry(22, 14), new T.MeshBasicMaterial({ color: new T.Color(k[4]).multiplyScalar(k[3]), side: T.DoubleSide }));
      pm.position.set(k[0], k[1], k[2]); pm.lookAt(0, 0, 0); es.add(pm);
    });
    var pg = new T.PMREMGenerator(renderer); ENV = pg.fromScene(es, .035).texture; pg.dispose();
  }

  /* the hotel's skin: physically based granite panels drawn procedurally (stack bond, fine joints, per-panel tone, grain),
     dark metal frames and panels; detail fades out before it gets small enough to shimmer */
  var WALLC = [col('#ece6db'), col('#e2dbcd'), col('#d9d1c2')], FRAMEC = col('#3b3a36');
  function skinMat(o) {
    var m = new T.MeshStandardMaterial(Object.assign({ vertexColors: true, side: T.DoubleSide, transparent: true, opacity: 1, roughness: .86, metalness: 0, envMap: ENV, envMapIntensity: .32, shadowSide: T.BackSide,
      polygonOffset: true, polygonOffsetFactor: 1, polygonOffsetUnits: 1 }, o || {}));
    m.onBeforeCompile = function (sh) {
      sh.uniforms.uCut = { value: CUT };
      sh.vertexShader = 'varying vec3 vLP;\nvarying vec3 vLN;\n' + sh.vertexShader.replace('#include <begin_vertex>', '#include <begin_vertex>\n vLP = position; vLN = normal;');
      var W0 = WALLC.map(function (c) { return 'vec3(' + c.map(function (v) { return v.toFixed(4); }).join(',') + ')'; });
      sh.fragmentShader = 'uniform vec3 uCut;\nvarying vec3 vLP;\nvarying vec3 vLN;\nfloat hb(vec2 p){ return fract(sin(dot(p, vec2(12.9898, 78.233))) * 43758.5453); }\n' + sh.fragmentShader
        .replace('#include <color_fragment>', '#include <color_fragment>\n' +
          ' float isB = step(distance(vColor.rgb, ' + W0[0] + '), .012) + step(distance(vColor.rgb, ' + W0[1] + '), .012);\n' +
          ' float isF = step(distance(vColor.rgb, vec3(' + FRAMEC.map(function (v) { return v.toFixed(4); }).join(',') + ')), .02);\n' +
          ' if (isB < .5 && isF < .5) diffuseColor.rgb *= .62;\n if (isB > .5 && abs(vLN.y) > .5) diffuseColor.rgb *= vec3(.60, .59, .56);\n if (isB > .5 && abs(vLN.y) < .5) {\n' +
          // granite cladding (drawing: 화강석): 1.2 × 0.6 m panels, stack bond, fine joints, per-panel tone, a flamed-stone grain up close
          '  vec2 p = abs(vLN.x) > .5 ? vec2(vLP.z, vLP.y) : vec2(vLP.x, vLP.y);\n' +
          '  float pW = 1.2, pH = .6, row = floor(p.y / pH), cid = floor(p.x / pW);\n' +
          '  vec2 f = vec2(fract(p.x / pW) * pW, fract(p.y / pH) * pH); vec2 fw = fwidth(p); float aa = max(max(fw.x, fw.y), 1e-5);\n' +
          '  float jy = min(f.y, pH - f.y), jx = min(f.x, pW - f.x);\n' +
          '  float jw = max(.006, min(aa * .9, .02)), mh = 1. - smoothstep(jw - fw.y * .75, jw + fw.y * .75, jy), mv = 1. - smoothstep(jw - fw.x * .75, jw + fw.x * .75, jx);\n' +
          '  float det = 1. - smoothstep(.03, .09, aa), fine = 1. - smoothstep(.0015, .005, aa);\n' +
          '  float jt = max(mh, mv) * det, h = hb(vec2(cid, row)), h2 = hb(vec2(row * 1.3, cid));\n' +
          '  float g1 = hb(floor(p * 240.)), g2 = hb(floor(p * 70.) + 7.);\n' +
          '  diffuseColor.rgb *= vec3(.62, .605, .575);\n' +
          '  vec3 st = diffuseColor.rgb * mix(1., .9 + .15 * h, det) * (1. - .035 * det * smoothstep(0., pH, f.y)) * vec3(1., 1. - .015 * h2 * det, 1. - .03 * h2 * det) * (1. + fine * ((g1 - .5) * .11 + (g2 - .5) * .06));\n' +
          '  float soil = .03 * (1. - smoothstep(0., 1.2, p.y));\n' +
          '  diffuseColor.rgb = mix(st, diffuseColor.rgb * .5, jt * .85) * (1. - soil);\n' +
          ' }')
        .replace('#include <roughnessmap_fragment>', '#include <roughnessmap_fragment>\n roughnessFactor = mix(roughnessFactor, .38, isF);')
        .replace('#include <metalnessmap_fragment>', '#include <metalnessmap_fragment>\n metalnessFactor = mix(metalnessFactor, .55, isF);')
        .replace('#include <lights_fragment_end>', '#include <lights_fragment_end>\n reflectedLight.directDiffuse *= uKey; reflectedLight.indirectDiffuse *= uFill;')
        .replace('#include <dithering_fragment>', '#include <dithering_fragment>\n if (!gl_FrontFacing) gl_FragColor.rgb = uCut;');
      sh.uniforms.uKey = SKINL.key; sh.uniforms.uFill = SKINL.fill;
      sh.fragmentShader = 'uniform float uKey;\nuniform float uFill;\n' + sh.fragmentShader;
    };
    m.userData.tm = 1; return m;
  }
  var SKINL = { key: { value: 2.7 }, fill: { value: .62 } };

  /* ------------------------------------------------------------------ building facts (from the drawings) */
  // drawing 2026. 11: B2 · B1 · 1F~7F, max height 22.95m. Plate depths from the plans; storey heights are our assumption
  // (1F 3.9 + 6 × 3.0 = 21.9 to the roof slab, parapet to 22.95)
  var FL = [
    { id: 'B2', y: -7.5, h: 3.6, d: 13.75, base: true },
    { id: 'B1', y: -3.9, h: 3.9, d: 13.75, base: true },
    { id: '1F', y: 0, h: 3.9, d: 9.2 },
    { id: '2F', y: 3.9, h: 3.0, d: 9.2 },
    { id: '3F', y: 6.9, h: 3.0, d: 9.2 },
    { id: '4F', y: 9.9, h: 3.0, d: 9.2 },
    { id: '5F', y: 12.9, h: 3.0, d: 9.2 },
    { id: '6F', y: 15.9, h: 3.0, d: 6.2 },
    { id: '7F', y: 18.9, h: 3.0, d: 5.1 }
  ];
  var ROOF = 21.9, BW = 19.4, LOT = [-1.04, -.71, 24.28, 14.91], SC = [11.6, -7.1];   // SC: lot centre (world x, z)
  W.FL = FL; W.ROOF = ROOF; W.SC = SC;
  function exOff(i) { return S.explode * (6 + i * 2.6); }
  W.floorY = function (i) { return FL[i].y + exOff(i); };

  var Z = {  // zone colours
    w: '#e3a999', wd: '#efcfc5', m: '#9fc2ce', md: '#c9dde3', r: '#e4c999', cafe: '#d8d1c4', circ: '#f4f2ee', core: '#bdbab3',
    park: '#d9d7d1', plant: '#c9c7c0', pool: '#86c3cc', wood: '#b98d5f', green: '#33503f', white: '#fbfaf7', linen: '#ffffff',
    steel: '#a7abaf', dark: '#3a3936', burg: '#6e2430', olive: '#7a8442', sand: '#ddd3c2', stone: '#cfcac0', glassC: '#a9bfc5'
  };

  /* ------------------------------------------------------------------ scene graph */
  var gMap = new T.Group(), gCtx = new T.Group(), gSite = new T.Group(), gBld = new T.Group(), gOver = new T.Group(), gFrame = new T.Group();
  var floors = [];        // { g, mat, emat, skin, smat, glass, gmat, slab, plane, y }
  var CLIP_TOP = new T.Plane(new V3(0, -1, 0), 80), CLIP_X = new T.Plane(new V3(-1, 0, 0), 1e6), CX = [CLIP_X];
  var ctxMat, ctxEdge, treeMat, trunkMat, roadMats = [], waterMat, parkMat, railMat, lidMat, pitMat, pit, lid;

  function init(canvas) {
    renderer = new T.WebGLRenderer({ canvas: canvas, antialias: true, powerPreference: 'high-performance', logarithmicDepthBuffer: !/[?&]nolog/.test(location.search) });
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.localClippingEnabled = true;
    renderer.shadowMap.enabled = true; renderer.shadowMap.type = T.PCFSoftShadowMap;
    renderer.outputEncoding = T.sRGBEncoding; W.R = renderer; W.scene = function () { return scene; };
    renderer.toneMapping = T.ACESFilmicToneMapping; renderer.toneMappingExposure = .74;
    makeEnv();
    W.dbg = (/[?&]dbg=([a-z,]+)/.exec(location.search) || [0, ''])[1];
    scene = new T.Scene(); scene.background = PAPER.clone(); scene.fog = new T.Fog(PAPER.clone(), 3000, 16000);
    cam = new T.PerspectiveCamera(30, 16 / 9, 0.3, 40000);
    hemi = new T.HemisphereLight(0xffffff, 0xd9d4ca, 0.95); scene.add(hemi);
    sun = new T.DirectionalLight(0xfff4e6, 0.55); sun.castShadow = true; sun.shadow.mapSize.set(4096, 4096);
    var sc = sun.shadow.camera; sc.left = -70; sc.right = 70; sc.top = 70; sc.bottom = -70; sc.near = 1; sc.far = 400; sun.shadow.bias = -0.0004; sun.shadow.normalBias = 0.05;
    sun.position.set(7 - 60, 140, -7 + 90); sun.target.position.set(7, 0, -7); scene.add(sun); scene.add(sun.target);
    [gMap, gCtx, gSite, gFrame, gBld, gOver].forEach(function (g) { scene.add(g); });
    W.street = new T.PointLight(0xffc27a, 0, 34, 1.6); W.street.position.set(5, 2.2, 7); scene.add(W.street);
    W.street2 = new T.PointLight(0xffd4a0, 0, 26, 1.6); W.street2.position.set(-6, 2.5, -4); scene.add(W.street2);
    resize(); window.addEventListener('resize', resize);
  }
  function resize() {
    var w = window.innerWidth, h = window.innerHeight;
    renderer.setSize(w, h, false); cam.aspect = w / h; cam.updateProjectionMatrix();
  }

  /* ------------------------------------------------------------------ map */
  function riseMat(base, fade) {
    base.onBeforeCompile = function (sh) {
      sh.uniforms.uRise = W.uRise; sh.uniforms.uFd = W.uFd;
      sh.vertexShader = 'attribute float aD;\nuniform float uRise;\nuniform float uFd;\nvarying float vFade;\nvarying float vKk;\n' + sh.vertexShader.replace('#include <begin_vertex>',
        '#include <begin_vertex>\n float kk = clamp((uRise * 2650.0 - aD) / 140.0, 0.0, 1.0); kk = kk * kk * (3.0 - 2.0 * kk); vKk = kk; transformed.y *= max(kk, 0.002);\n vFade = 1.0 - smoothstep(uFd, uFd * 2.4, length((modelViewMatrix * vec4(transformed, 1.0)).xyz));');
      sh.fragmentShader = 'varying float vKk;\n' + sh.fragmentShader.replace('void main() {', 'void main() {\n if (vKk < .03) discard;');
      if (fade) sh.fragmentShader = 'varying float vFade;\n' + sh.fragmentShader.replace('#include <output_fragment>', '#include <output_fragment>\n gl_FragColor.a *= vFade;');
      if (base.userData.facade) {
        sh.vertexShader = sh.vertexShader.replace('varying float vFade;', 'varying float vFade;\nvarying float vY;\nvarying float vWall;\nvarying float vDist;').replace('#include <project_vertex>', '#include <project_vertex>\n vY = transformed.y; vWall = 1.0 - step(.5, abs(normal.y)); vDist = -mvPosition.z;');
        sh.fragmentShader = 'varying float vY;\nvarying float vWall;\nvarying float vDist;\n' + sh.fragmentShader.replace('#include <output_fragment>',
          ' float fy = fract((vY - .6) / 3.3); float fw = fwidth(vY / 3.3) * 1.2; float ln = 1.0 - smoothstep(0.0, max(fw, .012), min(fy, 1.0 - fy));\n' +
          ' float near = 1.0 - smoothstep(120.0, 420.0, vDist); float base = 1.0 - smoothstep(0.0, 2.2, vY);\n' +
          ' outgoingLight *= 1.0 - vWall * (ln * .11 * near + base * .10 + .03);\n#include <output_fragment>');
      }
    };
    return base;
  }
  W.uRise = { value: 1 }; W.uFd = { value: 1e5 };

  function buildMap(M) {
    // ground with a hole over the basement, and a lid that lifts away when we dig
    var big = 30000, hx0 = -1.0, hx1 = 24.0, hz0 = -14.55, hz1 = .68;
    var gm = new T.MeshLambertMaterial({ color: 0xece9e2, clippingPlanes: CX }); W.groundMat = gm;
    [[-big, -big, hx0, big], [hx1, -big, big, big], [hx0, -big, hx1, hz0], [hx0, hz1, hx1, big]].forEach(function (r) {
      var g = new T.PlaneGeometry(r[2] - r[0], r[3] - r[1]); g.rotateX(-Math.PI / 2); var m = new T.Mesh(g, gm);
      m.position.set((r[0] + r[2]) / 2, -0.02, (r[1] + r[3]) / 2); m.receiveShadow = true; m.renderOrder = -10; gMap.add(m);
    });
    lidMat = new T.MeshLambertMaterial({ color: 0xece9e2, transparent: true, clippingPlanes: CX });
    var lg = new T.PlaneGeometry(hx1 - hx0, hz1 - hz0); lg.rotateX(-Math.PI / 2); lid = new T.Mesh(lg, lidMat); lid.position.set((hx0 + hx1) / 2, -0.015, (hz0 + hz1) / 2); lid.receiveShadow = true; gMap.add(lid);
    // the pit: retaining walls + floor, open at the top
    var pb = new MB(), PC = '#c4bfb4', dz = -8.0;
    pb.box(-1.0, -.68, 24.0, -.36, dz, 0, PC, { nobot: true }); pb.box(-1.0, 14.23, 24.0, 14.55, dz, 0, PC, { nobot: true });
    pb.box(-1.0, -.36, -.68, 14.23, dz, 0, PC, { nobot: true }); pb.box(23.68, -.36, 24.0, 14.23, dz, 0, PC, { nobot: true });
    pb.box(-1.0, -.68, 24.0, 14.55, dz - .4, dz, '#bdb8ad');
    pitMat = new T.MeshLambertMaterial({ vertexColors: true, transparent: true, side: T.DoubleSide, clippingPlanes: CX });
    pit = pb.mesh(pitMat); pit.add(pb.lines(lineMat(INK, .35))); gMap.add(pit);

    function shapesMesh(list, y, mat, minPts) {
      var shapes = [];
      list.forEach(function (fl) {
        if (fl.length < (minPts || 6)) return; var s = new T.Shape();
        for (var i = 0; i < fl.length; i += 2) { if (i) s.lineTo(fl[i], -fl[i + 1]); else s.moveTo(fl[i], -fl[i + 1]); }
        shapes.push(s);
      });
      var g = new T.ShapeGeometry(shapes); g.rotateX(-Math.PI / 2);
      var m = new T.Mesh(g, mat); m.position.y = y; m.renderOrder = -8; return m;
    }
    // water + parks painted into one texture (even-odd fill is robust to the stitched river rings)
    var X0 = -14000, X1 = 14000, Z0 = -16000, Z1 = 12000, N = 4096, cv = document.createElement('canvas'); cv.width = cv.height = N;
    var cg = cv.getContext('2d'), sx = N / (X1 - X0), sz = N / (Z1 - Z0);
    function paint(list, fill) {
      cg.fillStyle = fill;
      list.forEach(function (fl) { if (fl.length < 6) return; cg.beginPath(); for (var i = 0; i < fl.length; i += 2) { var px = (fl[i] - X0) * sx, pz = (fl[i + 1] - Z0) * sz; if (i) cg.lineTo(px, pz); else cg.moveTo(px, pz); } cg.closePath(); cg.fill(); });
    }
    paint(M.parks, '#dfe3d6'); paint(M.water, '#cbd9de');
    var wt = new T.CanvasTexture(cv); wt.anisotropy = 8; wt.encoding = T.sRGBEncoding;
    waterMat = new T.MeshBasicMaterial({ map: wt, transparent: true, depthWrite: false, depthTest: false, clippingPlanes: CX });
    parkMat = waterMat;
    var wg = new T.PlaneGeometry(X1 - X0, Z1 - Z0); wg.rotateX(-Math.PI / 2);
    var wm = new T.Mesh(wg, waterMat); wm.position.set((X0 + X1) / 2, .015, (Z0 + Z1) / 2); wm.renderOrder = -8; gMap.add(wm);

    // roads as ribbons (with a soft kerb ribbon underneath)
    var WID = { 0: 30, 1: 22, 2: 13, 3: 7.5, 4: 4.5 };
    function ribbons(lines, wid, y) {
      var p = [];
      lines.forEach(function (fl) {
        for (var i = 0; i + 3 < fl.length; i += 2) {
          var ax = fl[i], az = fl[i + 1], bx = fl[i + 2], bz = fl[i + 3], dx = bx - ax, dz = bz - az, l = Math.hypot(dx, dz) || 1, nx = -dz / l * wid / 2, nz = dx / l * wid / 2;
          p.push(ax + nx, y, az + nz, bx + nx, y, bz + nz, bx - nx, y, bz - nz, ax + nx, y, az + nz, bx - nx, y, bz - nz, ax - nx, y, az - nz);
          // round joint
          for (var j = 0; j < 6; j++) { var a0 = j / 6 * 6.2832, a1 = (j + 1) / 6 * 6.2832, r = wid / 2; p.push(bx, y, bz, bx + Math.cos(a1) * r, y, bz + Math.sin(a1) * r, bx + Math.cos(a0) * r, y, bz + Math.sin(a0) * r); }
        }
      });
      return segGeoTri(p);
    }
    function segGeoTri(p) { var g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(p, 3)); return g; }
    [4, 3, 2, 1, 0].forEach(function (k) {
      var L = M.roads[k] || []; if (!L.length) return;
      var kerb = new T.MeshBasicMaterial({ color: 0xd8d4cb, transparent: true, depthWrite: false, depthTest: false, clippingPlanes: CX });
      var top = new T.MeshBasicMaterial({ color: 0xfbfaf8, transparent: true, depthWrite: false, depthTest: false, clippingPlanes: CX });
      var a = new T.Mesh(ribbons(L, WID[k] + (k <= 1 ? 3 : 1.6), 0.03 + (4 - k) * 0.004), kerb); a.renderOrder = -7; gMap.add(a);
      var b = new T.Mesh(ribbons(L, WID[k], 0.05 + (4 - k) * 0.004), top); b.renderOrder = -6; gMap.add(b);
      roadMats.push({ k: k, kerb: kerb, top: top });
    });
    // metro lines (drawn in their colours, faded in for the high views)
    var rp = [], rc = [];
    M.rail.forEach(function (r) {
      var c = new T.Color(r.c), fl = r.p;
      for (var i = 0; i + 3 < fl.length; i += 2) {
        var ax = fl[i], az = fl[i + 1], bx = fl[i + 2], bz = fl[i + 3], dx = bx - ax, dz = bz - az, l = Math.hypot(dx, dz) || 1, w = 9, nx = -dz / l * w / 2, nz = dx / l * w / 2, y = 0.4;
        rp.push(ax + nx, y, az + nz, bx + nx, y, bz + nz, bx - nx, y, bz - nz, ax + nx, y, az + nz, bx - nx, y, bz - nz, ax - nx, y, az - nz);
        for (var j = 0; j < 6; j++) rc.push(c.r, c.g, c.b);
      }
    });
    var rg = new T.BufferGeometry(); rg.setAttribute('position', new T.Float32BufferAttribute(rp, 3)); rg.setAttribute('color', new T.Float32BufferAttribute(rc, 3));
    railMat = new T.MeshBasicMaterial({ vertexColors: true, transparent: true, depthWrite: false, depthTest: false, opacity: 0, clippingPlanes: CX });
    var rm = new T.Mesh(rg, railMat); rm.renderOrder = 6;   // lines read over the blocks, as on a transit map gMap.add(rm);

    // context buildings: walls + roofs, rising in a wave from the site
    var G2 = [{ P: [], N: [], AD: [], C: [] }, { P: [], N: [], AD: [], C: [] }], E = [], ED = [], LMC = [.66, .72, .8], PLC = [1, 1, 1];
    M.bld.forEach(function (b) {
      var P, N, AD;
      var h = b[0], fl = b.slice(2), n = fl.length / 2, pts = [];
      for (var i = 0; i < n; i++) pts.push(new T.Vector2(fl[i * 2], fl[i * 2 + 1]));
      var cx = 0, cz = 0; pts.forEach(function (p) { cx += p.x; cz += p.y; }); cx /= n; cz /= n;
      var d = Math.hypot(cx - SC[0], cz - SC[1]), gg = G2[d < 180 ? 0 : 1]; P = gg.P; N = gg.N; AD = gg.AD; var CC = gg.C, col = b[1] === 2 ? LMC : PLC;
      // orientation
      var area = 0; for (i = 0; i < n; i++) { var p0 = pts[i], p1 = pts[(i + 1) % n]; area += p0.x * p1.y - p1.x * p0.y; }
      if (area > 0) pts.reverse();
      for (i = 0; i < n; i++) {
        var a = pts[i], c = pts[(i + 1) % n], dx = c.x - a.x, dz = c.y - a.y, l = Math.hypot(dx, dz) || 1, nx = dz / l, nz = -dx / l;
        P.push(a.x, 0, a.y, c.x, 0, c.y, c.x, h, c.y, a.x, 0, a.y, c.x, h, c.y, a.x, h, a.y);
        for (var j = 0; j < 6; j++) { N.push(nx, 0, nz); AD.push(d); CC.push(col[0], col[1], col[2]); }
        E.push(a.x, h, a.y, c.x, h, c.y, a.x, 0, a.y, a.x, h, a.y); ED.push(d, d, d, d);
      }
      var tri = T.ShapeUtils.triangulateShape(pts, []);
      tri.forEach(function (t) { t.forEach(function (ix) { P.push(pts[ix].x, h, pts[ix].y); N.push(0, 1, 0); AD.push(d); CC.push(col[0], col[1], col[2]); }); });
    });
    var cm0 = new T.MeshLambertMaterial({ color: 0xffffff, vertexColors: true, transparent: true, side: T.DoubleSide, polygonOffset: true, polygonOffsetFactor: 1, polygonOffsetUnits: 1, clippingPlanes: CX }); cm0.userData.facade = 1; ctxMat = riseMat(cm0);
    G2.forEach(function (gg, k) {
      var bg = new T.BufferGeometry();
      bg.setAttribute('position', new T.Float32BufferAttribute(gg.P, 3)); bg.setAttribute('normal', new T.Float32BufferAttribute(gg.N, 3)); bg.setAttribute('aD', new T.Float32BufferAttribute(gg.AD, 1)); bg.setAttribute('color', new T.Float32BufferAttribute(gg.C, 3));
      var bm = new T.Mesh(bg, ctxMat); bm.castShadow = k === 0; bm.receiveShadow = true; bm.frustumCulled = false; gCtx.add(bm); ghost(bm, function (pm) { riseMat(pm); });
    });
    var eg = new T.BufferGeometry(); eg.setAttribute('position', new T.Float32BufferAttribute(E, 3)); eg.setAttribute('aD', new T.Float32BufferAttribute(ED, 1));
    ctxEdge = riseMat(new T.LineBasicMaterial({ color: INK, transparent: true, opacity: .28, depthWrite: false, clippingPlanes: CX }), true);
    var el = new T.LineSegments(eg, ctxEdge); el.frustumCulled = false; gCtx.add(el);

    // street trees along the streets around the block (procedural: one every ~9 m on both kerbs)
    var TP = [], OCC = [];
    [[2, 7.9, 9], [3, 5.2, 23], [1, 12.6, 9]].forEach(function (rw) {
      (M.roads[rw[0]] || []).forEach(function (fl) {
        for (var i = 0; i + 3 < fl.length; i += 2) {
          var ax = fl[i], az = fl[i + 1], bx = fl[i + 2], bz = fl[i + 3], dx = bx - ax, dz = bz - az, l = Math.hypot(dx, dz);
          if (l < 6 || Math.hypot(ax - SC[0], az - SC[1]) > 560) continue;
          var nx = -dz / l, nz = dx / l;
          for (var u = 4; u < l - 3; u += rw[2]) {
            for (var sd = -1; sd <= 1; sd += (rw[0] === 3 ? 4 : 2)) {
              var x = ax + dx * u / l + nx * rw[1] * sd, z = az + dz * u / l + nz * rw[1] * sd;
              if (Math.hypot(x - SC[0], z - SC[1]) < 42) continue;
              var key = Math.round(x / 6) + ':' + Math.round(z / 6); if (OCC[key]) continue; OCC[key] = 1;
              TP.push(x, z, Math.hypot(x - SC[0], z - SC[1]));
            }
          }
        }
      });
    });
    var tn = TP.length / 3, cg2 = new T.IcosahedronGeometry(1, 3), tg2 = new T.CylinderGeometry(.12, .16, 1, 5);
    treeMat = riseMat(new T.MeshLambertMaterial({ color: 0x9fb08a, transparent: true, clippingPlanes: CX }));
    trunkMat = riseMat(new T.MeshLambertMaterial({ color: 0x8a7f70, transparent: true, clippingPlanes: CX }));
    // trees close to the camera dissolve instead of blocking the view
    [treeMat, trunkMat].forEach(function (m) {
      var prev = m.onBeforeCompile;
      m.onBeforeCompile = function (sh) {
        prev(sh);
        sh.vertexShader = sh.vertexShader.replace('varying float vFade;', 'varying float vFade;\nvarying float vNear;').replace('#include <project_vertex>', '#include <project_vertex>\n vNear = smoothstep(34.0, 62.0, -mvPosition.z);');
        sh.fragmentShader = 'varying float vNear;\n' + sh.fragmentShader.replace('#include <output_fragment>', '#include <output_fragment>\n gl_FragColor.a *= vNear; if (gl_FragColor.a < .02) discard;');
      };
    });
    var crowns = new T.InstancedMesh(cg2, treeMat, tn), trunks = new T.InstancedMesh(tg2, trunkMat, tn), mx = new T.Matrix4(), q = new T.Quaternion(), sc = new T.Vector3(), ps = new T.Vector3();
    var ad = new Float32Array(tn);
    for (var ti = 0; ti < tn; ti++) {
      var x = TP[ti * 3], z = TP[ti * 3 + 1], hh = 8 + ((ti * 7919) % 13) / 13 * 3, rr = 1.5 + ((ti * 104729) % 11) / 11 * .6;
      ad[ti] = TP[ti * 3 + 2];
      sc.set(rr, rr * 1.7, rr); ps.set(x, hh - rr * 1.3, z); mx.compose(ps, q, sc); crowns.setMatrixAt(ti, mx);
      sc.set(1, hh - rr * 2.4, 1); ps.set(x, (hh - rr * 2.4) / 2, z); mx.compose(ps, q, sc); trunks.setMatrixAt(ti, mx);
    }
    crowns.geometry.setAttribute('aD', new T.InstancedBufferAttribute(ad, 1)); trunks.geometry.setAttribute('aD', new T.InstancedBufferAttribute(ad, 1));
    crowns.castShadow = true; crowns.receiveShadow = true; crowns.frustumCulled = trunks.frustumCulled = false;
    gCtx.add(crowns); gCtx.add(trunks);
  }

  /* the earth seen in section: a hatched face on the cut plane, open where the basement is */
  var earth, earthMat;
  function buildEarth() {
    var c = document.createElement('canvas'); c.width = c.height = 64; var g = c.getContext('2d');
    g.fillStyle = '#d9d2c3'; g.fillRect(0, 0, 64, 64); g.strokeStyle = 'rgba(80,70,55,.35)'; g.lineWidth = 2;
    for (var i = -64; i < 128; i += 16) { g.beginPath(); g.moveTo(i, 64); g.lineTo(i + 64, 0); g.stroke(); }
    var tex = new T.CanvasTexture(c); tex.wrapS = tex.wrapT = T.RepeatWrapping; tex.repeat.set(1, 1);
    earthMat = new T.MeshBasicMaterial({ map: tex, transparent: true, opacity: 0, depthWrite: false, side: T.DoubleSide });
    var b = new MB(), parts = [[-120, -16, -14.55, 0], [.68, -16, 120, 0], [-14.55, -16, .68, -8.4]];
    var geo = new T.BufferGeometry(), P = [], U = [];
    parts.forEach(function (r) {
      var z0 = r[0], y0 = r[1], z1 = r[2], y1 = r[3];
      P.push(0, y0, z0, 0, y0, z1, 0, y1, z1, 0, y0, z0, 0, y1, z1, 0, y1, z0);
      U.push(z0 / 4, y0 / 4, z1 / 4, y0 / 4, z1 / 4, y1 / 4, z0 / 4, y0 / 4, z1 / 4, y1 / 4, z0 / 4, y1 / 4);
    });
    geo.setAttribute('position', new T.Float32BufferAttribute(P, 3)); geo.setAttribute('uv', new T.Float32BufferAttribute(U, 2));
    earth = new T.Mesh(geo, earthMat); earth.renderOrder = 2; gMap.add(earth);
    // B1 section: the core face beyond the cut, lightly hatched so it reads as 'beyond', not as a blank box
    var hc = document.createElement('canvas'); hc.width = hc.height = 64; var hg = hc.getContext('2d');
    hg.fillStyle = '#f1eee8'; hg.fillRect(0, 0, 64, 64); hg.strokeStyle = 'rgba(90,85,75,.22)'; hg.lineWidth = 1.5;
    for (var k = -64; k < 128; k += 12) { hg.beginPath(); hg.moveTo(k, 64); hg.lineTo(k + 64, 0); hg.stroke(); }
    var ht = new T.CanvasTexture(hc); ht.wrapS = ht.wrapT = T.RepeatWrapping;
    coreHatchMat = new T.MeshBasicMaterial({ map: ht, transparent: true, opacity: 0, depthWrite: false, side: T.DoubleSide });
    // the court's far wall seen in the sunken-court section: lightly hatched concrete beyond the cut
    var cg = new T.PlaneGeometry(13.75, 7.5, 1, 1), uv = cg.attributes.uv;
    for (var q = 0; q < uv.count; q++) uv.setXY(q, uv.getX(q) * 13.75 / 1.6, uv.getY(q) * 7.5 / 1.6);
    cg.rotateY(Math.PI / 2); coreHatch = new T.Mesh(cg, coreHatchMat); coreHatch.position.set(-.32, -7.5 / 2, -13.75 / 2); coreHatch.renderOrder = 3; gMap.add(coreHatch);
  }
  var coreHatch, coreHatchMat;

  /* ------------------------------------------------------------------ site: parcel outline, rings, dims */
  var parcelLine, parcelN = 0, parcelFill, rings = [], dimLines, hdimLines, sdimLines, sunLine;
  function buildSite() {
    var L = LOT, pts = [[L[0], L[1]], [L[2], L[1]], [L[2], L[3]], [L[0], L[3]]], a = [], n = 0;
    for (var i = 0; i < 4; i++) {
      var p = pts[i], q = pts[(i + 1) % 4], d = Math.hypot(q[0] - p[0], q[1] - p[1]), k = Math.round(d / .4);
      for (var j = 0; j < k; j++) { a.push(p[0] + (q[0] - p[0]) * j / k, .12, -(p[1] + (q[1] - p[1]) * j / k), p[0] + (q[0] - p[0]) * (j + 1) / k, .12, -(p[1] + (q[1] - p[1]) * (j + 1) / k)); n += 2; }
    }
    parcelN = n; parcelLine = new T.LineSegments(segGeo(a), new T.LineBasicMaterial({ color: BRICK, transparent: true, depthTest: false })); parcelLine.renderOrder = 20; gSite.add(parcelLine);
    var fg = new T.PlaneGeometry(L[2] - L[0], L[3] - L[1]); fg.rotateX(-Math.PI / 2);
    parcelFill = new T.Mesh(fg, new T.MeshBasicMaterial({ color: BRICK, transparent: true, opacity: 0, depthWrite: false }));
    parcelFill.position.set((L[0] + L[2]) / 2, .1, -(L[1] + L[3]) / 2); parcelFill.renderOrder = 19; gSite.add(parcelFill);
    // walking rings (straight-line 300 m / 600 m / 1 km around the site)
    [300, 600, 1000].forEach(function (r, ix) {
      var p = [], nn = 200; for (var j = 0; j < nn; j++) { var t0 = j / nn * 6.2832, t1 = (j + 1) / nn * 6.2832; p.push(SC[0] + Math.cos(t0) * r, 1, SC[1] + Math.sin(t0) * r, SC[0] + Math.cos(t1) * r, 1, SC[1] + Math.sin(t1) * r); }
      var l = new T.LineSegments(segGeo(p), new T.LineDashedMaterial({ color: ix ? INK : BRICK, dashSize: r / 40, gapSize: r / 70, transparent: true, opacity: 0, depthWrite: false }));
      l.computeLineDistances(); l.renderOrder = 15; gSite.add(l); rings.push(l);
    });
    // dimension lines (lot + building) and section dims
    var t = .5, d = [], yy = .15;
    var dl = function (x0, z0, x1, z1, y) { d.push(x0, y, z0, x1, y, z1); };
    // lot frontage on the 8m road (south) and on the 6m road (west), drawn in the roads
    var zs = -(L[1] - 2.6), xw = L[0] - 2.4;
    dl(L[0], zs, L[2], zs, yy); dl(L[0], zs - t, L[0], zs + t, yy); dl(L[2], zs - t, L[2], zs + t, yy);
    dl(xw, -L[1], xw, -L[3], yy); dl(xw - t, -L[1], xw + t, -L[1], yy); dl(xw - t, -L[3], xw + t, -L[3], yy);
    dimLines = new T.LineSegments(segGeo(d), new T.LineBasicMaterial({ color: BRICK, transparent: true, opacity: 0, depthTest: false })); dimLines.renderOrder = 21; gOver.add(dimLines);
    d = [];
    // height at the SE corner (to the parapet, 22.95m) and the building width on top
    var HT = 22.95, xh = BW + 2.0;
    d.push(xh, 0, .6, xh, HT, .6, xh - t, HT, .6, xh + t, HT, .6, xh - t, 0, .6, xh + t, 0, .6);   // vertical: (x, y, z) directly
    dl(-.25, 1.6, BW + .25, 1.6, HT + .5); dl(-.25, 1.6 - t, -.25, 1.6 + t, HT + .5); dl(BW + .25, 1.6 - t, BW + .25, 1.6 + t, HT + .5);
    hdimLines = new T.LineSegments(segGeo(d), new T.LineBasicMaterial({ color: BRICK, transparent: true, opacity: 0, depthTest: false })); hdimLines.renderOrder = 21; gOver.add(hdimLines);
    // section dims along the cut face (x = 6.2), every floor line + the sun-angle envelope
    var s = [], X = 12.55;
    FL.forEach(function (f) { s.push(X, f.y, 1.2, X, f.y, 2.6); });
    s.push(X, 22.95, 1.2, X, 22.95, 2.6, X, FL[0].y, 2.2, X, 22.95, 2.2);
    sdimLines = new T.LineSegments(segGeo(s), new T.LineBasicMaterial({ color: BRICK, transparent: true, opacity: 0, depthTest: false })); sdimLines.renderOrder = 21; gOver.add(sdimLines);
    // the stepped north profile of the drawings: 2~5F at 9.2, 6F at 6.2, 7F at 5.1 (outer faces)
    var u = [X, 3.9, -9.45, X, 15.9, -9.45, X, 15.9, -9.45, X, 15.9, -6.45, X, 15.9, -6.45, X, 18.9, -6.45, X, 18.9, -6.45, X, 18.9, -5.35, X, 18.9, -5.35, X, 22.95, -5.35];
    sunLine = new T.LineSegments(segGeo(u), new T.LineDashedMaterial({ color: BRICK, dashSize: .5, gapSize: .35, transparent: true, opacity: 0, depthTest: false }));
    sunLine.computeLineDistances(); sunLine.renderOrder = 22; gOver.add(sunLine);
  }

  /* ------------------------------------------------------------------ structural frame (rises storey by storey) */
  var storeys = [];
  function buildFrame() {
    var fm = new T.MeshLambertMaterial({ color: 0xfbfaf7, transparent: true }), em = lineMat(INK, .35);
    var xs = [0.2, 4.95, 9.9, 14.6, 19.2], ys = [0.2, 4.6, 9.0];
    FL.forEach(function (f, i) {
      var b = new MB(), D = f.d, ylist = f.base ? [.2, 4.6, 9.2, 13.55] : ys.filter(function (v) { return v < D - .1; }).concat([D - .2]);
      var xlist = f.base ? [.2, 4.95, 9.9, 14.6, 19.2, 23.05] : xs;
      xlist.forEach(function (x) { ylist.forEach(function (y) { b.rect(x - .25, y - .25, .5, .5, 0, f.h - .3, '#fbfaf7'); }); });
      var top = i + 1 < FL.length ? FL[i + 1] : null, sd = top ? top.d : D;
      if (top) { if (f.base) b.box(-.3, -.3, 23.55, 14.05, f.h - .3, f.h, '#fbfaf7'); else b.box(0, 0, BW, Math.max(D, sd), f.h - .3, f.h, '#fbfaf7'); }
      else b.box(0, 0, BW, D, f.h - .3, f.h, '#fbfaf7');
      var g = new T.Group(), m = b.mesh(new T.MeshLambertMaterial({ vertexColors: true, transparent: true })); g.add(m); g.add(b.lines(em));
      g.position.y = f.y; gFrame.add(g); storeys.push({ g: g, f: f, m: m });
    });
  }

  /* ------------------------------------------------------------------ the building: per floor slab, interior, skin, glass */
  var FLC = [];       // floor contents filled by building.js
  W.MB = MB; W.Z = Z; W.FL = FL; W.BW = BW; W.LOT = LOT; W.col = col;
  function buildBuilding() {
    FL.forEach(function (f, i) {
      var g = new T.Group(); g.position.y = f.y;
      var plane = new T.Plane(new V3(0, -1, 0), 99);
      var clip = [plane, CLIP_TOP, CLIP_X];
      var mat = pocheMat({ clippingPlanes: clip }), smat = skinMat({ clippingPlanes: clip });
      var emat = new T.LineBasicMaterial({ color: INK, transparent: true, opacity: .42, clippingPlanes: clip, depthWrite: false });
      var esmat = new T.LineBasicMaterial({ color: INK, transparent: true, opacity: .4, clippingPlanes: clip, depthWrite: false });
      var gmat = new T.MeshStandardMaterial({ userData: { tm: 1 }, color: 0x26333a, roughness: .04, metalness: .2, envMap: ENV, envMapIntensity: 1.9, transparent: true, opacity: .78, emissive: 0xff9a3c, emissiveIntensity: 0, side: T.DoubleSide, clippingPlanes: clip, depthWrite: false });
      gmat.onBeforeCompile = function (sh) {   // lived-in night: each window has its own level and warmth, a few rooms dark
        sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\n#ifndef USE_COLOR\nattribute vec3 color;\n#endif\nvarying vec3 vWc; varying float vWy;').replace('#include <worldpos_vertex>', '#include <worldpos_vertex>\nvWc = color; vWy = (modelMatrix * vec4(transformed, 1.0)).y;');
        sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying vec3 vWc; varying float vWy;')
          .replace('#include <emissivemap_fragment>', '#include <emissivemap_fragment>\n{ float lv = abs(vWc.b - .502) < .02 ? vWc.r : .85; vec3 tint = mix(vec3(1., .55, .22), vec3(1., .74, .46), abs(vWc.b - .502) < .02 ? vWc.g : .5); float yy = fract((vWy + 20.) / 3.3); float fall = .78 + .3 * smoothstep(.2, .85, yy); totalEmissiveRadiance = vec3(totalEmissiveRadiance.r) * tint * lv * fall; }');
      };
      var water = new T.MeshLambertMaterial({ color: 0x7fc0ca, transparent: true, opacity: .92, emissive: 0x2f8fa0, emissiveIntensity: .18, clippingPlanes: clip });
      var lightM = new T.MeshBasicMaterial({ color: 0xffc27e, transparent: true, opacity: 0, clippingPlanes: clip });
      var parts = window.Building.floor(f, i);          // { inner: MB, skin: MB, glass: MB, water: MB, light: MB }
      var inner = parts.inner.mesh(mat); var il = parts.inner.lines(emat); il.renderOrder = 3; inner.add(il); g.add(inner); ghost(inner);
      var skin = parts.skin.mesh(smat); var sl = parts.skin.lines(esmat); sl.renderOrder = 3; skin.add(sl); g.add(skin); ghost(skin);
      var glass = parts.glass.mesh(gmat); glass.castShadow = false; glass.renderOrder = 4; skin.add(glass);
      var wt = parts.water.mesh(water); wt.castShadow = false; inner.add(wt);
      var lt = parts.light.mesh(lightM); lt.castShadow = false; lt.receiveShadow = false; inner.add(lt);
      if (parts.site && parts.site.p.length) { var stm = parts.site.mesh(mat), stl = parts.site.lines(emat); stl.renderOrder = 3; stm.add(stl); g.add(stm); ghost(stm); }
      gBld.add(g);
      floors.push({ g: g, f: f, i: i, plane: plane, mat: mat, emat: emat, smat: smat, esmat: esmat, gmat: gmat, wmat: water, lmat: lightM, inner: inner, skin: skin });
    });
    // roof
    var rb = window.Building.roof();
    var rmat = skinMat({ clippingPlanes: [CLIP_TOP, CLIP_X] }), rg = new T.Group(); rg.position.y = ROOF;
    var rm = rb.mesh(rmat); ghost(rm); rm.add(rb.lines(new T.LineBasicMaterial({ color: INK, transparent: true, opacity: .4, clippingPlanes: [CLIP_TOP, CLIP_X] }))); rg.add(rm);
    gBld.add(rg); W.roofG = rg; W.roofMat = rmat;
    // the blade sign
    W.sign = window.Building.sign(); rg.parent.add(W.sign);
    // showroom (units at 1:1 above the site)
    var sr = window.Building.showroom(), sg = new T.Group(); sg.position.y = window.Building.SHOW_Y;
    var smt = new T.MeshLambertMaterial({ vertexColors: true, transparent: true, side: T.DoubleSide });
    var sm = sr.m.mesh(smt); sm.add(sr.m.lines(new T.LineBasicMaterial({ color: INK, transparent: true, opacity: .45, depthWrite: false }))); sg.add(sm);
    var sgl = sr.gl.mesh(new T.MeshLambertMaterial({ color: 0x9fb6bd, transparent: true, opacity: .45, side: T.DoubleSide, depthWrite: false })); sgl.castShadow = false; sg.add(sgl);
    var slt = sr.lt.mesh(new T.MeshBasicMaterial({ color: 0xffd9a0, transparent: true })); slt.castShadow = false; sg.add(slt);
    gBld.add(sg); W.show = { g: sg, m: smt, others: [sm.children[0].material, sgl.material, slt.material] }; ghost(sm);
  }

  /* ------------------------------------------------------------------ overlays: path, devices */
  var path1, path1N = 0, head1, path2, path2N = 0, head2, devPts, devMat;
  function dotTex(hex) {
    var c = document.createElement('canvas'); c.width = c.height = 64; var g = c.getContext('2d');
    g.fillStyle = 'rgba(201,69,44,.22)'; g.beginPath(); g.arc(32, 32, 31, 0, 6.3); g.fill();
    g.fillStyle = hex || '#c9452c'; g.beginPath(); g.arc(32, 32, 15, 0, 6.3); g.fill();
    g.fillStyle = '#fff'; g.beginPath(); g.arc(32, 32, 6, 0, 6.3); g.fill();
    return new T.CanvasTexture(c);
  }
  function tube(P, color) {
    var cp = new T.CurvePath(); for (var i = 0; i < P.length - 1; i++) cp.add(new T.LineCurve3(new V3(P[i][0], P[i][1], -P[i][2]), new V3(P[i + 1][0], P[i + 1][1], -P[i + 1][2])));
    var tg = new T.TubeGeometry(cp, 600, .13, 6, false);
    var m = new T.Mesh(tg, new T.MeshBasicMaterial({ color: color, transparent: true, depthTest: false, depthWrite: false })); m.renderOrder = 30; m.frustumCulled = false;
    var h = new T.Points(segGeo([0, 0, 0]), new T.PointsMaterial({ map: dotTex(), size: 34, sizeAttenuation: false, transparent: true, depthTest: false, depthWrite: false })); h.renderOrder = 31; h.frustumCulled = false;
    gOver.add(m); gOver.add(h); return { m: m, h: h, cp: cp, n: tg.index.count };
  }
  function buildOverlays() {
    var P = window.Building.paths();
    path1 = tube(P.capsule, BRICK); path2 = tube(P.bath, 0x2f6f86);
    var D = window.Building.devices(), byLv = {};
    D.forEach(function (d) { (byLv[d[3]] = byLv[d[3]] || []).push(d[0], d[1], -d[2]); });
    devMat = new T.PointsMaterial({ map: dotTex(), size: 26, sizeAttenuation: false, transparent: true, opacity: 0, depthTest: false, depthWrite: false });
    devPts = Object.keys(byLv).map(function (lv) { var p = new T.Points(segGeo(byLv[lv]), devMat); p.renderOrder = 29; p.frustumCulled = false; p.userData.lv = +lv; gOver.add(p); return p; });
  }

  /* ------------------------------------------------------------------ labels (DOM, pinned to world points) */
  var labels = [], host;
  W.label = function (d) {          // { p:[x,y,z(plan y)], t, cls, key, pri, lv (floor index for explode), min, max, sub }
    var e = document.createElement('div'); e.className = 'tl ' + (d.cls || '');
    e.innerHTML = '<i></i><span>' + d.t + (d.sub ? '<small>' + d.sub + '</small>' : '') + '</span>';
    if (d.c) e.style.setProperty('--c', d.c);
    host.appendChild(e);
    var L = { el: e, d: d, v: new V3(d.p[0], d.p[1], d.plan === false ? d.p[2] : -d.p[2]), a: -1, w: (d.w || (d.t.replace(/<[^>]+>/g, '').length * 17 + 40)) };
    labels.push(L); labels.dirty = true; return L;
  };
  var pv = new V3(), placed = []; W._labels = labels;
  function tickLabels() {
    var D = window.DECK, k = D.scale || 1, np = 0, ww = window.innerWidth, wh = window.innerHeight, clear = D.clear || null, px = Math.max(0, (ww / k - 1920) / 2), py = Math.max(0, (wh / k - 1080) / 2);
    if (labels.dirty !== false) { labels.sort(function (a, b) { return (a.d.pri || 50) - (b.d.pri || 50); }); labels.dirty = false; }
    for (var i = 0; i < labels.length; i++) {
      var L = labels[i], d = L.d, a = d.key ? cl(S[d.key] * 1.25) : 1;
      if (d.only && d.only !== D.curId) a = 0;
      if (d.onlyFloor != null && d.onlyFloor !== S.focus) a = 0;
      if (d.need) a *= cl(S[d.need] * 1.25);
      if (d.min != null) a *= ss(d.min * .7, d.min, Math.exp(S.lr));
      if (d.max != null) a *= 1 - ss(d.max, d.max * 1.4, Math.exp(S.lr));
      if (d.lv != null) { a *= cl(S['f' + d.lv] * 1.5 - .2); L.v.y = d.p[1] + exOff(d.lv); }
      if (a > .02) {
        pv.copy(L.v).project(cam);
        if (pv.z > 1 || Math.abs(pv.x) > 1.05 || Math.abs(pv.y) > 1.05) a = 0;
        else {
          var x = ((pv.x * .5 + .5) * ww - ww / 2) / k + 960, y = ((-pv.y * .5 + .5) * wh - wh / 2) / k + 540;
          var cen = /road|dim|tag|far|water/.test(d.cls || ''), lmT = d.cls === 'lm', x0 = cen || lmT ? x - L.w / 2 : x - 10, x1 = x0 + L.w, y0 = lmT ? y - 64 : y - 18, y1 = lmT ? y - 24 : y + 18, hit = y0 < 96 - py || y > 1000 + py || x0 < 30 - px || x1 > 1890 + px || (x1 > 1770 + px && y0 < 196 - py);   // HUD and compass keep-out
          if (clear && x1 > clear[0] && x0 < clear[2] && y1 > clear[1] && y0 < clear[3]) hit = true;
          for (var j = 0; j < np && !hit; j++) { var b = placed[j]; if (x0 < b[2] && x1 > b[0] && y0 < b[3] && y1 > b[1]) hit = true; }
          if (hit) a = 0;
          else {
            if (!placed[np]) placed[np] = [0, 0, 0, 0]; var pb = placed[np++]; pb[0] = x0; pb[1] = y0; pb[2] = x1; pb[3] = y1;
            L.el.style.transform = 'translate(' + x.toFixed(1) + 'px,' + y.toFixed(1) + 'px)';
            if (d.cls && d.cls.indexOf('road') >= 0 && d.a2) {   // rotate along the road on screen
              var q = new V3(d.a2[0], 0, d.a2[1]).project(cam), ang = Math.atan2(-(q.y - pv.y) * wh, (q.x - pv.x) * ww) / DEG;
              if (ang > 90) ang -= 180; if (ang < -90) ang += 180; L.el.style.setProperty('--a', ang.toFixed(1) + 'deg');
            }
          }
        }
      }
      var cur = L.a < 0 ? 0 : L.a, tgt = a < .02 ? 0 : a; if (!D.shot && Math.abs(tgt - cur) > .09) tgt = cur + (tgt > cur ? .09 : -.09);
      if (tgt !== L.a) { L.a = tgt; L.el.style.opacity = tgt.toFixed(3); L.el.style.visibility = tgt > .01 ? 'visible' : 'hidden'; }
    }
  }

  /* ------------------------------------------------------------------ per frame */
  var cp = new V3(), ct = new V3(), tmpC = new T.Color(), last = 0;
  W.cam = function () { return cam; };
  function apply(dt) {
    // no idle orbit: the camera moves only when the story moves
    var r = Math.exp(S.lr), az = (S.az + drift) * DEG, el = S.el * DEG;
    ct.set(S.tx, S.ty, S.tz);
    cp.set(ct.x + r * Math.cos(el) * Math.sin(az), ct.y + r * Math.sin(el), ct.z + r * Math.cos(el) * Math.cos(az));
    cam.position.copy(cp); cam.lookAt(ct); cam.fov = S.fov; cam.near = Math.max(.1, r / 300); cam.far = Math.max(3000, r * 7 + 2500);
    var w = window.innerWidth, h = window.innerHeight;
    cam.setViewOffset(w, h, -S.shx * w, -S.shy * h, w, h); cam.updateProjectionMatrix();
    // night
    var nt = S.night;
    scene.background.copy(PAPER).lerp(DUSK, nt); scene.fog.color.copy(scene.background);
    scene.fog.near = 2000 + r * 4; scene.fog.far = 9000 + r * 10;
    hemi.intensity = .95 - .5 * nt; hemi.color.setHex(0xffffff).lerp(tmpC.setHex(0xa7b2cc), nt); hemi.groundColor.setHex(0xd9d4ca).lerp(tmpC.setHex(0x232838), nt);
    sun.intensity = (.55 + .25 * S.sun) * (1 - nt * .85);
    W.street.intensity = nt * 1.5; W.street2.intensity = nt * 1.1;
    W.groundMat.color.setHex(0xece9e2).lerp(tmpC.setHex(0x1b1f28), nt); lidMat.color.copy(W.groundMat.color);
    var sb = r < 170 ? 34 : 70; if (sb !== W.sb) { W.sb = sb; var scm = sun.shadow.camera; scm.left = scm.bottom = -sb; scm.right = scm.top = sb; scm.updateProjectionMatrix(); }
    SKINL.key.value = 2.7 - 1.6 * nt; SKINL.fill.value = .62 + .5 * nt;
    // map
    var near = 1 - ss(1500, 4200, r);
    roadMats.forEach(function (o) {
      var vis = o.k <= 1 ? 1 : o.k === 2 ? 1 - ss(5000, 9000, r) : o.k === 3 ? 1 - ss(1800, 3800, r) : 1 - ss(600, 1400, r);
      o.top.opacity = vis; o.kerb.opacity = vis * (1 - nt * .6);
      o.top.color.setHex(0xfbfaf8).lerp(tmpC.setHex(0x2b313d), nt); o.kerb.color.setHex(0xd8d4cb).lerp(tmpC.setHex(0x1a1f29), nt);
    });
    railMat.opacity = S.rail; waterMat.color.setHex(0xffffff).lerp(tmpC.setHex(0x1d2636), nt);
    W.uRise.value = S.rise;
    if (coreHatchMat) { coreHatchMat.opacity = S.b1s * .92; coreHatch.visible = S.b1s > .01; }
    ctxMat.opacity = S.ctx; ctxMat.color.setHex(0xffffff).lerp(tmpC.setHex(0x3a404d), nt); 
    if (treeMat) { treeMat.opacity = trunkMat.opacity = S.ctx * (1 - S.xsec); treeMat.visible = trunkMat.visible = S.xsec < .98; treeMat.depthWrite = S.ctx > .95; treeMat.color.setHex(0x9fb08a).lerp(tmpC.setHex(0x2c3a33), nt); trunkMat.color.setHex(0x8a7f70).lerp(tmpC.setHex(0x22252c), nt); }
    ctxEdge.opacity = S.ctx * (.28 - .1 * ss(2500, 6000, r)) * (1 - nt * .3); ctxEdge.color.setHex(INK).lerp(tmpC.setHex(0x8b93a6), nt);
    gCtx.visible = S.ctx > .01;
    W.uFd.value = Math.max(220, Math.exp(S.lr) * 1.6);
    // site
    parcelLine.geometry.setDrawRange(0, Math.floor(parcelN * cl(S.parcel))); parcelLine.visible = S.parcel > .01;
    parcelFill.material.opacity = .14 * S.pfill;
    rings.forEach(function (l, i) { l.material.opacity = cl(S.rings * 1.5 - i * .25) * .8; l.visible = S.rings > .01; });
    dimLines.material.opacity = S.dims; hdimLines.material.opacity = S.hdims; sdimLines.material.opacity = S.sdims; sunLine.material.opacity = S.sdims;
    // dig
    lidMat.opacity = 1 - cl(S.dig * 1.4); lid.visible = S.dig < .99; pit.visible = S.dig > .01 && S.explode < .5 && S.xsec < .5; pitMat.opacity = cl(S.dig * 2) * (1 - cl(S.explode * 2));
    // frame
    var nF = storeys.length;
    storeys.forEach(function (st, i) {
      var k = cl(S.frame * nF - i); st.g.visible = k > .02 && S.skin < 1; st.g.scale.y = Math.max(.001, k); st.m.material.opacity = 1;
      if (st.f.base) st.g.visible = st.g.visible && S.dig > .5;
    });
    // building floors
    CLIP_TOP.constant = S.cut; CLIP_X.constant = S.xsec > .01 ? S.xc + (1 - S.xsec) * 40 : 1e6;
    earth.visible = S.xsec > .01; earth.position.x = CLIP_X.constant - .02; earthMat.opacity = ss(.3, 1, S.xsec) * .95;
    var nS = FL.length;
    floors.forEach(function (o, i) {
      var y = FL[i].y + exOff(i); o.g.position.y = y;
      o.plane.constant = y + S.fcut;
      var fa = S['f' + i];
      var built = cl(S.skin * nS - i), inside = S.inside;
      var under = FL[i].base;
      var vis = (under ? (S.dig > .5 || S.explode > .02 || S.inside > .5) : true) && fa > .01 && built > 0;
      o.g.visible = vis;
      o.skin.visible = built > .02 && S.skin > .001;
      o.skin.scale.y = Math.max(.001, built);
      o.inner.visible = inside > .01 || built < 1 || S.xsec > .01 || S.fcut < 50 || S.cut < 30;
      var gfa = fa;
      o.mat.opacity = gfa; o.smat.opacity = gfa; o.smat.envMapIntensity = .32 * (1 - .92 * nt); o.gmat.envMapIntensity = 1.9 * (1 - .75 * nt);
      o.emat.opacity = .42 * gfa; o.esmat.opacity = .38 * gfa * (1 - nt * .3);
      o.gmat.opacity = (.78 + nt * .12) * gfa; o.gmat.emissiveIntensity = (nt * .95 + S.glow * .6) * 1.25;
      o.lmat.opacity = (nt * .9 + S.glow) * gfa;
      o.wmat.opacity = .92 * gfa;
    });
    var sh = W.show; sh.g.visible = S.show > .01; sh.m.opacity = S.show; sh.others[0].opacity = .45 * S.show; sh.others[1].opacity = .45 * S.show; sh.others[2].opacity = S.show;
    sh.g.position.y = window.Building.SHOW_Y + (1 - S.show) * 6;
    W.roofG.position.y = ROOF + exOff(FL.length - 1) + S.explode * 2; W.roofG.visible = S.roof > .01 && S.skin > .98;
    W.roofMat.opacity = S.roof * S.f8; W.roofMat.envMapIntensity = .32 * (1 - .92 * nt);
    if (W.sign) { W.sign.visible = S.skin > .9 && S.explode < .05 && S.xsec < .5 && S.fcut > 50 && S.f8 > .9 && S.f2 > .9; W.sign.material && (W.sign.material.emissiveIntensity = nt); }
    // overlays
    if (path1) {
      path1.m.geometry.setDrawRange(0, Math.floor(path1.n * cl(S.path) / 3) * 3); path1.m.visible = S.path > .005; path1.h.visible = S.path > .01 && S.path < .995;
      if (path1.h.visible) { var pp = path1.cp.getPointAt(cl(S.path)); path1.h.geometry.attributes.position.setXYZ(0, pp.x, pp.y, pp.z); path1.h.geometry.attributes.position.needsUpdate = true; }
      path2.m.geometry.setDrawRange(0, Math.floor(path2.n * cl(S.path2) / 3) * 3); path2.m.visible = S.path2 > .005; path2.h.visible = S.path2 > .01 && S.path2 < .995;
      if (path2.h.visible) { var p2 = path2.cp.getPointAt(cl(S.path2)); path2.h.geometry.attributes.position.setXYZ(0, p2.x, p2.y, p2.z); path2.h.geometry.attributes.position.needsUpdate = true; }
      devMat.opacity = S.dev; devPts.forEach(function (p) { var lv = p.userData.lv; p.visible = S.dev > .01 && S['f' + lv] > .5; p.position.y = exOff(lv); });
    }
    // sun follows the target so shadows stay crisp near the building
    sun.target.position.set(10.5, 0, -6.5); var sk = W.sunK || [62, 78, 118]; sun.position.set(10.5 + sk[0], sk[1], -6.5 + sk[2]);
    ghostTick();
    if (W.dbg) { if (W.dbg.indexOf('nosh') >= 0) sun.castShadow = false; if (W.dbg.indexOf('noenv') >= 0) floors.forEach(function (o) { o.smat.envMapIntensity = 0; }); if (W.dbg.indexOf('nohemi') >= 0) hemi.intensity = .1; }
  }

  function hud() {
    // compass: screen angle of true north
    var D = window.DECK; if (!D || !W.north) return;
    var a = new V3(S.tx, 0, S.tz).project(cam), b = new V3(S.tx + W.north[0] * 20, 0, S.tz + W.north[1] * 20).project(cam);
    var ang = Math.atan2((b.x - a.x) * window.innerWidth, (b.y - a.y) * window.innerHeight) / DEG;
    D.compass(ang);
    // scale bar: metres per deck pixel at the target
    var r = Math.exp(S.lr), vis = 2 * r * Math.tan(S.fov * DEG / 2);
    D.scalebar(vis);
  }

  var running = false;
  function frame(t) {
    requestAnimationFrame(frame);
    var dt = Math.min(.05, (t - last) / 1000 || 0); last = t;
    var q0 = performance.now(); apply(dt); var q1 = performance.now(); renderer.render(scene, cam); var q2 = performance.now(); tickLabels(); var q3 = performance.now(); hud();
    var P = W.perf || (W.perf = { a: 0, r: 0, l: 0, n: 0 }); P.a += q1 - q0; P.r += q2 - q1; P.l += q3 - q2; P.n++;
  }

  W.init = function (canvas, labelHost) {
    host = labelHost; init(canvas);
    var M = window.MAPDATA; W.north = M.meta.north;
    buildMap(M); buildEarth(); buildSite(); buildFrame(); buildBuilding(); buildOverlays();
    // filmic tone mapping only on the realistic hotel materials; the map, model city and diagrams keep their flat colours
    scene.traverse(function (o) { var ms = o.material ? (Array.isArray(o.material) ? o.material : [o.material]) : []; ms.forEach(function (m) { if (!(m.userData && m.userData.tm)) m.toneMapped = false; }); });
    window.Building.labels(W);
    // map labels: stations, roads, the river, districts
    var LC = { '언주역': '#BDB092', '신논현역': '#BDB092', '강남역': '#00A84D', '역삼역': '#00A84D', '선릉역': '#00A84D', '선정릉역': '#BDB092', '논현역': '#747F00', '학동역': '#747F00', '강남구청역': '#747F00', '신사역': '#EF7C1C', '교대역': '#00A84D', '고속터미널역': '#EF7C1C', '양재역': '#EF7C1C', '압구정역': '#EF7C1C', '삼성역': '#00A84D', '사평역': '#BDB092', '반포역': '#747F00', '서초역': '#00A84D' };
    M.st.forEach(function (s) {
      if (s.d > 4200) return;
      var dist = s.d < 1300 ? Math.round(s.d / 10) * 10 + 'm' : (s.d / 1000).toFixed(1) + 'km';
      W.label({ p: [s.x, 2, s.z], plan: false, t: s.n, sub: s.d < 1100 ? dist : '', cls: 'st', c: LC[s.n] || '#16181d', key: 'st', pri: s.d < 900 ? 1 : 20, min: s.d < 700 ? 120 : s.d < 1300 ? 600 : 1400, max: 12000 });
    });
    M.labels.forEach(function (l) {
      if (l.d > 1800) return;
      var a = l.a * DEG;
      W.label({ p: [l.x, 1, l.z], plan: false, a2: [l.x + Math.cos(a) * 30, l.z + Math.sin(a) * 30], t: l.t, cls: 'road', key: 'rlab', pri: 30 + Math.round(l.d / 100), min: 120, max: l.d < 600 ? 4000 : 6000, w: l.t.length * 26 + 30 });
    });
    // landmarks (OSM names and heights): towers and heritage sites
    (M.lm || []).forEach(function (l) {
      var park = l.k === 'p';
      W.label({ p: [l.x, park ? 2 : l.h + 3, l.z], plan: false, t: l.n, sub: park ? (l.sub || '') : l.h >= 60 ? l.h + 'm' : '', cls: 'lm' + (park ? ' park' : ''), key: 'st', pri: park ? 9 : l.h >= 200 ? 2 : Math.max(4, Math.round(10 + l.d / 300 - l.h / 40)), min: park ? 900 : 380, max: l.d < 1200 ? 9000 : 14000, w: l.n.length * 17 + 70 });
    });
    [300, 600, 1000].forEach(function (r) { var a = 2.45; W.label({ p: [SC[0] + Math.cos(a) * r, 1, SC[1] + Math.sin(a) * r], plan: false, t: r < 1000 ? r + 'm' : '1km', cls: 'dim', key: 'rings', pri: 3, min: r * 1.2, max: r * 9, w: 70 }); });
    W.label({ p: [-1250, 1, -3900], plan: false, t: '한 강', cls: 'water', key: 'water', pri: 60, min: 3000, w: 140 });
    // warm-up: compile every material once while hidden behind the boot screen, so no scene stalls on first use
    try { var hid = []; scene.traverse(function (o) { if (!o.visible) { hid.push(o); o.visible = true; } }); renderer.compile(scene, cam); hid.forEach(function (o) { o.visible = false; }); } catch (e) {}
    running = true; requestAnimationFrame(frame);
    W.ready = true;
  };

  /* ------------------------------------------------------------------ transitions */
  var tw = null;
  W.go = function (st, o) {            // st: partial state; everything else falls back to DEF
    o = o || {};
    var tgt = {}, kk;
    for (kk in DEF) tgt[kk] = st[kk] != null ? st[kk] : DEF[kk];
    if (st.r != null) tgt.lr = Math.log(st.r);
    if (st.t) { tgt.tx = st.t[0]; tgt.ty = st.t[1]; tgt.tz = -st.t[2]; }
    // keep the orbit continuous: fold drift into az and take the short way round
    S.az += drift; drift = 0;
    var d = ((tgt.az - S.az) % 360 + 540) % 360 - 180; tgt.az = S.az + d;
    if (tw) tw.kill();
    if (o.instant) { for (kk in tgt) S[kk] = tgt[kk]; return null; }
    var dur = o.dur != null ? o.dur : 2.4;
    // the camera flies; the rest settles a little faster
    var camK = ['tx', 'ty', 'tz', 'lr', 'az', 'el', 'fov', 'shx', 'shy'], a = {}, b = {};
    for (kk in tgt) { if (camK.indexOf(kk) >= 0) a[kk] = tgt[kk]; else b[kk] = tgt[kk]; }
    tw = gsap.timeline();
    tw.to(S, Object.assign({ duration: dur, ease: o.ease || 'power3.inOut' }, a), 0);
    var seq = st.seq || {};
    var later = {};
    Object.keys(b).forEach(function (q) { if (seq[q]) later[q] = b[q]; });
    // choreography: annotations leave at once; a subject that is replaced stays until its successor is half in;
    // stacked floor plates swap out-then-in so two plans never double-expose
    var ANN = ['rings', 'st', 'rlab', 'dims', 'sdims', 'hdims', 'path', 'path2', 'dev', 'tags', 'ftag', 'pin', 'zt', 'rdim', 'cdim', 'b1s', 'zones', 'pfill'],
      SUBJ = ['skin', 'roof', 'show', 'explode', 'inside', 'frame'], FLR = ['f0', 'f1', 'f2', 'f3', 'f4', 'f5', 'f6', 'f7', 'f8'];
    var g0 = Math.min(dur, 1.6), lag = o.lag || 0, grp = { now: {}, annOut: {}, subIn: {}, subOut: {}, flOut: {}, flIn: {}, cam: {}, ctxIn: {} };
    var subjIn = SUBJ.some(function (q) { return b[q] != null && !seq[q] && b[q] > S[q] + .01; });
    Object.keys(b).forEach(function (q) {
      if (seq[q]) return;
      var dn = b[q] < S[q] - .01, up = b[q] > S[q] + .01;
      if (q === 'explode') { grp.cam[q] = b[q]; return; }   // floors travel with the camera so the subject stays framed
      if (q === 'ctx' && up) { grp.ctxIn[q] = b[q]; return; }  // context fills in after the subject has settled
      if (ANN.indexOf(q) >= 0 && dn) grp.annOut[q] = b[q];
      else if (SUBJ.indexOf(q) >= 0 && dn && subjIn) grp.subOut[q] = b[q];
      else if (SUBJ.indexOf(q) >= 0 && up) grp.subIn[q] = b[q];
      else if (FLR.indexOf(q) >= 0 && dn) grp.flOut[q] = b[q];
      else if (FLR.indexOf(q) >= 0 && up) grp.flIn[q] = b[q];
      else grp.now[q] = b[q];
    });
    var flSwap = Object.keys(grp.flOut).length && Object.keys(grp.flIn).length;
    var put = function (v, d, at, e) { if (Object.keys(v).length) tw.to(S, Object.assign({ duration: d, ease: e || 'power2.inOut' }, v), at); };
    put(grp.now, g0, lag);
    put(grp.annOut, .32, 0, 'power1.out');
    put(grp.subIn, g0 * .75, lag);
    put(grp.subOut, g0 * .7, lag + g0 * .4);
    put(grp.flOut, flSwap ? g0 * .38 : g0, lag);
    put(grp.flIn, flSwap ? g0 * .55 : g0, lag + (flSwap ? g0 * .22 : 0));
    put(grp.cam, dur, 0, o.ease || 'power3.inOut');
    put(grp.ctxIn, g0 * .8, lag + dur * .45);
    Object.keys(later).forEach(function (q) { var sq = seq[q]; var v = {}; v[q] = later[q]; tw.to(S, Object.assign({ duration: sq[1], ease: sq[2] || 'power1.inOut' }, v), sq[0]); });
    return tw;
  };
  W.kill = function () { if (tw) tw.kill(); };
})();
/* building: HOTEL AT YEOKSAM on the architect's drawings (역삼동 604-10, 2026. 11).
   Plan coordinates in metres: x east along 논현로105길 (8m road, south), y north (6m road 봉은사로18길 on the west).
   Origin = inner SW corner of the 2~5F plate. The 2~5F plate is 19.4 × 9.2 inside (19.6 × 9.4 on centre lines),
   6F 6.2 deep, 7F 5.1 deep. Stair, lift and their walls are where the drawings put them; partitions are ours.
   Heights are floor-local (0 = top of that floor's slab). */
(function () {
  'use strict';
  var T = window.THREE;
  var B = window.Building = {};
  function W() { return window.World; }

  var WALL = '#ece6db', WALL2 = '#e2dbcd', FRAME = '#3b3a36', CONC = '#c9c5bc', SLAB = '#f6f4ef', PAVE = '#dcd8cf', ASPH = '#a19e98', GREEN = '#9aae86';
  var BW = 19.4, TK = .25;                                   // inner width; walls stand outside the plan line
  var SX = 3.2, LX0 = 4.95, LX1 = 7.25, CY = 2.7;           // stair east wall, lift shaft, core north wall (fixed)
  var LOT = [-1.04, -.71, 24.28, 14.91];                     // 25.32 × 15.62 (drawing 25.34 × 15.68)
  var BAS = [0, 0, 23.25, 13.75];                            // basement, inside the retaining walls
  var SUNK = [10.06, 9.32, 16.2, 13.74];                     // sunken court, open to the sky, floor at B2
  var LIFT = [17.5, 5.9, 21.8, 13.0];                        // car lift at grade
  var PARK = 16.45;                                          // basement parking east of this wall
  var CAFE_E = 15.2;                                         // 1F enclosure ends here; pilotis drive to the car lift
  B.BW = BW; B.LOT = LOT; B.BAS = BAS; B.SUNK = SUNK; B.TK = TK;

  /* ---------------------------------------------------------- helpers */
  var PL = 0;   // each floor-finish layer sits a hair above the last, so overlapping plates never share a plane (no z-fighting)
  function plate(mb, x, y, w, d, c) { mb.rect(x, y, w, d, 0, .03 + Math.min(PL++, 15) * .0025, c, { edge: false }); }
  function wallx(mb, x, y0, y1, h, c, t) { t = t || .06; mb.box(x - t, y0, x + t, y1, 0, h, c || '#fbfaf7'); }
  function wally(mb, y, x0, x1, h, c, t) { t = t || .06; mb.box(x0, y - t, x1, y + t, 0, h, c || '#fbfaf7'); }
  // a rectangle minus axis-aligned holes, as cells (no seams drawn) plus outline edges
  function cells(mb, r, holes, zb, zt, c) {
    var xs = [r[0], r[2]], ys = [r[1], r[3]];
    holes.forEach(function (h) { [h[0], h[2]].forEach(function (v) { if (v > r[0] && v < r[2]) xs.push(v); }); [h[1], h[3]].forEach(function (v) { if (v > r[1] && v < r[3]) ys.push(v); }); });
    var u = function (a) { return a.filter(function (v, i) { return a.indexOf(v) === i; }).sort(function (p, q) { return p - q; }); };
    xs = u(xs); ys = u(ys);
    for (var i = 0; i < xs.length - 1; i++) for (var j = 0; j < ys.length - 1; j++) {
      var cx = (xs[i] + xs[i + 1]) / 2, cy = (ys[j] + ys[j + 1]) / 2;
      if (holes.some(function (h) { return cx > h[0] && cx < h[2] && cy > h[1] && cy < h[3]; })) continue;
      mb.box(xs[i], ys[j], xs[i + 1], ys[j + 1], zb, zt, c, { edge: false });
    }
    [r].concat(holes).forEach(function (h) { outline(mb, h[0], h[1], h[2], h[3], zt); });
  }
  function outline(mb, x0, y0, x1, y1, z) { var e = mb.e; e.push(x0, z, -y0, x1, z, -y0, x1, z, -y0, x1, z, -y1, x1, z, -y1, x0, z, -y1, x0, z, -y1, x0, z, -y0); }

  /* ---------------------------------------------------------- the skin: granite + dark metal (drawing: 금속패널 및 화강석 마감)
     side: 'S' (y = at, outward −y), 'N' (y = at, outward +y), 'W' (x = at, outward −x), 'E' (x = at, outward +x).
     u runs along the wall (x for S/N, y for W/E), v up from the floor. ops: [u0, u1, v0, v1, kind]. */
  function sbox(mb, side, at, u0, u1, v0, v1, d0, d1, c, o) {     // d measured outward from the plan line
    if (side === 'S') mb.box(u0, at - d1, u1, at - d0, v0, v1, c, o);
    else if (side === 'N') mb.box(u0, at + d0, u1, at + d1, v0, v1, c, o);
    else if (side === 'W') mb.box(at - d1, u0, at - d0, u1, v0, v1, c, o);
    else mb.box(at + d0, u0, at + d1, u1, v0, v1, c, o);
  }
  function face(sk, gl, side, at, ua, ub, h, ops, o) {
    o = o || {}; var colr = o.col || WALL, deep = o.deep || 0;
    var us = [ua, ub]; ops.forEach(function (p) { us.push(p[0], p[1]); });
    us = us.filter(function (v, i, a) { return a.indexOf(v) === i; }).sort(function (a, b) { return a - b; });
    for (var i = 0; i < us.length - 1; i++) {
      var u0 = us[i], u1 = us[i + 1], um = (u0 + u1) / 2, vs = [0, h];
      ops.forEach(function (p) { if (p[0] <= um && p[1] >= um) vs.push(p[2], p[3]); });
      vs = vs.sort(function (a, b) { return a - b; });
      for (var j = 0; j < vs.length - 1; j += 2) if (vs[j + 1] - vs[j] > .001) sbox(sk, side, at, u0, u1, vs[j], vs[j + 1], 0, TK, colr);
    }
    ops.forEach(function (p) { opening(sk, gl, side, at, p, deep); });
  }
  // a deep metal-lined opening: glass set back, a projecting metal surround, mullions on wide lights
  function opening(sk, gl, side, at, p, deep) {
    var u0 = p[0], u1 = p[1], v0 = p[2], v1 = p[3], kind = p[4] || 'win', ft = .06, pr = TK + deep;
    if (kind === 'solid') { sbox(sk, side, at, u0, u1, v0, v1, .04, TK - .03, FRAME); return; }
    sbox(gl, side, at, u0, u1, v0, v1, .08, .11, kind === 'store' ? '#9fb6bd' : winCol(), { edge: false });
    sbox(sk, side, at, u0 - ft, u0, v0, v1, -.02, pr, FRAME); sbox(sk, side, at, u1, u1 + ft, v0, v1, -.02, pr, FRAME);   // jambs
    sbox(sk, side, at, u0 - ft, u1 + ft, v1, v1 + ft, -.02, pr, FRAME);                                                  // head
    if (kind !== 'door' && kind !== 'store') sbox(sk, side, at, u0 - ft, u1 + ft, v0 - ft, v0, -.02, pr + .03, FRAME);   // sill
    var n = Math.max(1, Math.round((u1 - u0) / (kind === 'store' ? 1.6 : 1.05)));
    for (var k = 1; k < n; k++) { var um = u0 + (u1 - u0) * k / n; sbox(sk, side, at, um - .022, um + .022, v0, v1, .05, .13, FRAME, { edge: false }); }
    if (kind === 'store' || (v1 - v0) > 2.2) { var vt = v1 - .55; sbox(sk, side, at, u0, u1, vt - .02, vt + .02, .05, .13, FRAME, { edge: false }); }   // transom
  }
  // lived-in night: per window level + warmth packed into the glass vertex colour
  var wSeed = 7;
  function wRnd() { wSeed = (wSeed * 16807) % 2147483647; return wSeed / 2147483647; }
  function winCol() { var dark = wRnd() < .16, lv = dark ? .04 : .55 + .45 * wRnd(), wm = wRnd(); var hx = function (v) { return ('0' + Math.round(v * 255).toString(16)).slice(-2); }; return '#' + hx(lv) + hx(wm) + '80'; }
  // the slab edge read as a thin band, the granite band of each storey
  function band(sk, D, h, x0, x1, o) {
    o = o || {}; var b0 = h - .3, b1 = h;
    sbox(sk, 'S', 0, x0 - TK, x1 + TK, b0, b1, -.01, TK + .02, WALL2, { edge: false });
    if (!o.noN) sbox(sk, 'N', D, x0 - TK, x1 + TK, b0, b1, -.01, TK + .02, WALL2, { edge: false });
    sbox(sk, 'W', x0, -TK, D + TK, b0, b1, -.01, TK + .02, WALL2, { edge: false });
    sbox(sk, 'E', x1, -TK, D + TK, b0, b1, -.01, TK + .02, WALL2, { edge: false });
    // a thin dark reveal under each band
    sbox(sk, 'S', 0, x0 - TK, x1 + TK, b0 - .035, b0, .015, TK + .03, FRAME, { edge: false });
    if (!o.noN) sbox(sk, 'N', D, x0 - TK, x1 + TK, b0 - .035, b0, .015, TK + .03, FRAME, { edge: false });
    sbox(sk, 'W', x0, -TK, D + TK, b0 - .035, b0, .015, TK + .03, FRAME, { edge: false });
    sbox(sk, 'E', x1, -TK, D + TK, b0 - .035, b0, .015, TK + .03, FRAME, { edge: false });
  }

  /* ---------------------------------------------------------- interior pieces */
  function core(mb, h, o) {
    var Z = W().Z, hw = h - .3; o = o || {};
    plate(mb, SX, 0, LX0 - SX, CY, Z.circ);
    // stair: two flights along x, landing on the west (as drawn)
    mb.rect(0, 0, SX, CY, 0, .05, '#d6d2ca');
    mb.rect(.06, .06, .78, CY - .12, 0, h / 2, '#e1ddd5');
    for (var i = 0; i < 9; i++) {
      mb.rect(3.1 - (i + 1) * .25, .06, .25, 1.24, 0, (i + 1) * h / 20, '#e7e3db');
      mb.rect(.84 + i * .25, 1.4, .25, 1.24, 0, Math.min(hw - .05, h / 2 + (i + 1) * h / 20), '#e7e3db');
    }
    mb.rect(.84, 1.3, 2.3, .1, 0, Math.min(hw, h / 2 + 1.0), '#cfcbc4', { edge: false });   // the wall between the flights
    // lift: shaft + car, stainless door to the lobby (west)
    mb.rect(LX0, .05, LX1 - LX0, 2.6, 0, hw, '#8f8c86');
    mb.rect(LX0 - .03, .72, .04, 1.2, 0, 2.2, '#c9cdd0', { edge: true });
    // core walls
    wallx(mb, SX, 0, 1.15, hw, '#cfcbc4'); wallx(mb, SX, 2.1, CY, hw, '#cfcbc4');   // stair door at y 1.15..2.1
    if (!o.open) wally(mb, CY, 0, SX, hw, '#cfcbc4');
  }
  function car(mb, x, y, w, d, c) {   // nose north
    w = w || 1.85; d = d || 4.7; c = c || '#9ea6ad';
    mb.rect(x + .12, y + .25, w - .24, d - .5, .18, .62, c);
    mb.rect(x + .3, y + 1.35, w - .6, d - 2.55, .8, .52, '#4b5560');
    mb.rect(x + .32, y + 1.4, w - .64, d - 2.65, 1.32, .04, c, { edge: false });
    [[.04, .7], [.04, d - 1.25], [w - .2, .7], [w - .2, d - 1.25]].forEach(function (q) { mb.rect(x + q[0], y + q[1], .16, .6, 0, .5, '#25282d', { edge: false }); });
  }
  function carX(mb, x, y, L, w, c) {  // nose east
    L = L || 4.7; w = w || 1.85; c = c || '#9ea6ad';
    mb.rect(x + .25, y + .12, L - .5, w - .24, .18, .62, c);
    mb.rect(x + 1.35, y + .3, L - 2.55, w - .6, .8, .52, '#4b5560');
    mb.rect(x + 1.4, y + .32, L - 2.65, w - .64, 1.32, .04, c, { edge: false });
    [[.7, .04], [L - 1.25, .04], [.7, w - .2], [L - 1.25, w - .2]].forEach(function (q) { mb.rect(x + q[0], y + q[1], .6, .16, 0, .5, '#25282d', { edge: false }); });
  }
  function pool(mb, wt, x, y, w, d) {
    var t = .16, H = .55;
    mb.rect(x, y, w, t, 0, H, '#e9eef0'); mb.rect(x, y + d - t, w, t, 0, H, '#e9eef0'); mb.rect(x, y, t, d, 0, H, '#e9eef0'); mb.rect(x + w - t, y, t, d, 0, H, '#e9eef0');
    mb.rect(x + t, y + t, w - 2 * t, d - 2 * t, 0, .05, '#5aa6b2', { edge: false });
    wt.rect(x + t, y + t, w - 2 * t, d - 2 * t, .05, .44, '#7fc0ca', { edge: false });
  }
  function sauna(mb, lt, x, y, w, d, h, doorS) {
    mb.rect(x, y, w, d, 0, h, '#a97c4f');
    var fy = doorS ? y - .02 : y + d - .02;
    mb.rect(x + .2, fy, w - .4, .04, .4, .45, '#8a6440', { edge: false });
    lt.rect(x + .3, fy - (doorS ? .02 : -.02), .9, .03, .6, 2.0, '#ffcf8a', { edge: false });
  }
  // seated showers along a wall: n stalls from (x, y) stepping along u ('x' or 'y'); the wall is behind
  function showers(mb, x, y, n, step, along, wallSide) {
    for (var i = 0; i < n; i++) {
      var px = along === 'x' ? x + i * step : x, py = along === 'y' ? y + i * step : y;
      mb.rect(px, py, .45, .45, 0, .42, '#ffffff');
      if (along === 'x') { mb.rect(px - .1, wallSide === 'S' ? py - .18 : py + .58, .04, .6, 0, 1.3, '#e9eef0'); mb.rect(px + .15, wallSide === 'S' ? py - .14 : py + .6, .15, .04, .9, 1.8, '#9aa0a6', { edge: false }); }
      else { mb.rect(wallSide === 'W' ? px - .18 : px + .58, py - .1, .6, .04, 0, 1.3, '#e9eef0'); mb.rect(wallSide === 'W' ? px - .14 : px + .6, py + .15, .04, .15, .9, 1.8, '#9aa0a6', { edge: false }); }
    }
  }
  function lockers(mb, x, y, w, d, h, c) { mb.rect(x, y, w, d, 0, h, c || '#b98d5f'); var n = Math.max(1, Math.round(Math.max(w, d) / .4)); for (var i = 1; i < n; i++) { if (w > d) mb.rect(x + w * i / n - .01, y - .01, .02, d + .02, .1, h - .2, '#7b5b3a', { edge: false }); else mb.rect(x - .01, y + d * i / n - .01, w + .02, .02, .1, h - .2, '#7b5b3a', { edge: false }); } }
  function vanity(mb, x, y, w, along, n) {   // counter with bowls + mirror strip
    if (along === 'x') { mb.rect(x, y, w, .55, 0, .82, '#e7e1d6'); for (var i = 0; i < n; i++) mb.cyl(x + (i + .5) * w / n, y + .28, .16, .82, .9, '#ffffff', 12); mb.rect(x, y + .5, w, .03, 1.1, .8, '#cfd6d8', { edge: false }); }
    else { mb.rect(x, y, .55, w, 0, .82, '#e7e1d6'); for (var j = 0; j < n; j++) mb.cyl(x + .28, y + (j + .5) * w / n, .16, .82, .9, '#ffffff', 12); mb.rect(x + .02, y, .03, w, 1.1, .8, '#cfd6d8', { edge: false }); }
  }
  function lounger(mb, x, y, c) { mb.rect(x, y, .65, 1.8, 0, .32, c || '#b98d5f'); mb.rect(x + .04, y + 1.25, .57, .5, .32, .25, c || '#b98d5f', { edge: false }); }

  /* a column of capsules, long axis along x (2.2), 1.2 apart along y, two tiers; the open end faces 'E' or 'W' */
  function capsCol(mb, lt, x0, y0, n, face) {
    var L = 2.2, Wd = 1.2;
    for (var i = 0; i < n; i++) {
      var y = y0 + i * Wd;
      mb.rect(x0, y + .02, L, Wd - .04, 0, .12, '#d8d2c6');
      [[.12, 1.18], [1.18, 2.24]].forEach(function (tier) {
        mb.rect(x0, y + .02, L, Wd - .04, tier[0], tier[1] - tier[0], '#f7f4ef');
        var fx = face === 'W' ? x0 - .015 : x0 + L - .015;
        mb.rect(fx, y + .17, .03, Wd - .34, tier[0] + .14, .78, '#e6d3b0', { edge: true });
        lt.rect(fx + (face === 'W' ? -.012 : .012), y + .2, .03, Wd - .4, tier[0] + .2, .66, '#ffd49a', { edge: false });
      });
      mb.rect(x0, y + .02, L, Wd - .04, 2.24, .04, '#e9e5dd');
    }
    for (var k = 1; k < n; k += 2) {
      var ly = y0 + k * Wd, lx = face === 'W' ? x0 - .3 : x0 + L + .02;
      mb.rect(lx, ly - .22, .28, .44, 0, .04, '#9aa0a6', { edge: false }); mb.rect(lx, ly - .2, .28, .03, 0, 1.35, '#9aa0a6', { edge: false }); mb.rect(lx, ly + .17, .28, .03, 0, 1.35, '#9aa0a6', { edge: false });
    }
  }
  /* a standing-height single cabin: window on the facade (south), door to the corridor (north) */
  function cabin(mb, lt, x, y, w, d, tint) {
    plate(mb, x + .05, y + .05, w - .1, d - .1, tint);
    wallx(mb, x + w, y, y + d, 2.25);
    wally(mb, y + d, x, x + w - .8, 2.25);
    var by = y + .12;
    mb.rect(x + .12, by, w - .3, 1.0, 0, .42, '#e5d6bd'); mb.rect(x + .16, by + .04, w - .38, .92, .42, .16, '#ffffff');
    mb.rect(x + .12, by + .02, .4, .08, .42, .5, '#ffffff', { edge: false });
    mb.rect(x + w - .62, y + d - .62, .4, .42, 0, 1.9, '#b98d5f');
    lt.rect(x + .2, by + .4, w - .5, .2, 2.05, .02, '#ffd49a', { edge: false });
  }
  /* the standard room: window south, bed across the window, bath pod by the door, system wall */
  function room(mb, gl, lt, x, y, w, d) {
    plate(mb, x + .02, y + .02, w - .04, d - .04, '#d9c3a0');
    mb.rect(x + .05, y + .1, w - .25, 1.5, 0, .3, '#cbb08a');
    mb.rect(x + .08, y + .13, w - .31, 1.44, .3, .22, '#ffffff');
    mb.rect(x + .12, y + .9, w - .8, .62, .52, .05, '#6e7a3c', { edge: false });
    mb.rect(x + w - .55, y + .15, .3, 1.4, .3, .5, '#f4f1ea');
    mb.rect(x + w - .22, y + .12, .1, 1.46, 0, 1.15, '#2f4a3c');
    mb.rect(x + w - 1.0, y + d - 1.6, .92, 1.55, 0, 2.3, '#dfe8ea');
    gl.rect(x + w - 1.02, y + d - 1.25, .03, 1.1, .1, 2.2, '#9fb6bd', { edge: false });
    mb.rect(x + .02, y + 1.75, .36, d - 1.8, 0, 2.2, '#b98d5f');
    mb.rect(x + .38, y + 2.1, .02, .5, .9, .6, '#6e2430', { edge: false });
    lt.rect(x + w - .25, y + .2, .05, 1.3, 1.16, .03, '#ffd49a', { edge: false });
    mb.cyl(x + .3, y + 1.75, .09, .55, .85, '#f3e7cf', 10);
  }

  /* ---------------------------------------------------------- one floor */
  B.floor = function (f, i) {
    var MB = W().MB, Z = W().Z;
    var inner = new MB(), skin = new MB(), glass = new MB(), water = new MB(), light = new MB(), site = new MB();   // site: outdoor pieces, always drawn
    var h = f.h, hw = h - .3, D = f.d, id = f.id; PL = 0;

    if (f.base) {
      var women = id === 'B1', tint = women ? Z.w : Z.m, dry = women ? Z.wd : Z.md;
      // slab: B2 is solid; B1 is open over the sunken court (the court floor is at B2)
      cells(inner, [BAS[0] - .3, BAS[1] - .3, BAS[2] + .3, BAS[3] + .3], women ? [SUNK] : [], -.3, 0, SLAB);
      if (women) cells(inner, [BAS[0], BAS[1], PARK, BAS[3]], [[SUNK[0] - .3, SUNK[1] - .3, SUNK[2], SUNK[3]]], 0, .03, Z.circ); else plate(inner, BAS[0], BAS[1], PARK - BAS[0], BAS[3] - BAS[1], Z.circ);
      core(inner, h, { open: true });
      // parking: circulating pallets reached by the car lift; one bay on B1 is the lift landing
      plate(inner, PARK, BAS[1], BAS[2] - PARK, BAS[3] - BAS[1], Z.park);
      wallx(inner, 16.32, BAS[1], BAS[3], hw, '#cfcbc4', .13);
      inner.rect(PARK + .5, .5, 6.0, 12.8, 0, .03, '#cfcdc6', { edge: false });
      for (var pk = 0; pk < 6; pk++) {
        var py = .7 + pk * 2.12; inner.rect(17.1, py, 5.4, 1.95, .03, .1, '#b8b6b0');
        var landing = women && pk === 4;
        if (!landing) carX(inner, 17.45, py + .05, 4.7, 1.85, ['#9ea6ad', '#4f5a66', '#d8d6d0', '#7d2f36', '#9ea6ad', '#2e3238'][(pk + (women ? 0 : 3)) % 6]);
      }
      [[16.7, .35], [22.6, .35], [16.7, 13.0], [22.6, 13.0]].forEach(function (q) { inner.rect(q[0], q[1], .45, .45, 0, 1.2, '#4b4e53'); });
      if (women) { inner.rect(17.4, 9.25, 5.0, .06, .03, .02, '#c9452c', { edge: false }); inner.rect(17.4, 10.8, 5.0, .06, .03, .02, '#c9452c', { edge: false }); }
      if (women) {
        // B1 · women: powder + lockers west, bath hall east, a screened view to the court, dry sauna, rest
        plate(inner, 0, CY, LX1, 5.3, dry); plate(inner, LX1, 0, 16.2 - LX1, SUNK[1], tint); plate(inner, 3.4, SUNK[1], SUNK[0] - 3.4, SUNK[3] - SUNK[1], tint);
        plate(inner, 0, 8.0, 3.4, BAS[3] - 8.0, dry);
        lockers(inner, .15, 3.0, .55, 4.6, 1.9); lockers(inner, 1.2, 7.35, 4.8, .5, 1.9); vanity(inner, 2.3, 3.0, 4.6, 'x', 6);
        inner.rect(2.2, 4.4, 2.9, 1.4, 0, .45, '#3a3936');   // bench
        wallx(inner, LX1, CY, 6.8, hw); wally(inner, 8.0, 0, 3.4, hw); wally(inner, 8.0, 4.4, LX1, hw);
        for (var tl = 0; tl < 3; tl++) { inner.rect(.25 + tl * 1.05, 8.3, .4, .6, 0, .45, '#ffffff'); wallx(inner, 1.05 + tl * 1.05, 8.05, 9.4, 2.1); }
        wally(inner, 9.45, 0, 3.4, 2.1);
        sauna(inner, light, .1, 10.4, 3.2, 3.2, 2.4, false);
        showers(inner, 7.7, .25, 12, .62, 'x', 'S'); showers(inner, 7.7, 2.4, 8, .62, 'y', 'W');
        pool(inner, water, 9.0, 3.4, 4.6, 3.6); pool(inner, water, 14.0, 3.4, 1.9, 2.0); pool(inner, water, 14.0, 5.9, 1.2, 1.9);
        // the court seen through frosted glass; the stair down to it (and out) on the east
        inner.box(SUNK[0], SUNK[1] - .08, SUNK[2], SUNK[1] + .08, 0, 1.3, '#e2ddd3'); inner.box(SUNK[0] - .08, SUNK[1], SUNK[0] + .08, SUNK[3] - 2.1, 0, 1.3, '#e2ddd3');
        glass.box(SUNK[0], SUNK[1] - .03, SUNK[2], SUNK[1] + .03, 1.3, hw, '#c7d4d8', { edge: false }); glass.box(SUNK[0] - .03, SUNK[1], SUNK[0] + .03, SUNK[3] - 2.1, 1.3, hw, '#c7d4d8', { edge: false });
        inner.box(SUNK[0] - .08, SUNK[3] - 2.1, SUNK[0] + .08, SUNK[3], 2.2, hw, '#e2ddd3'); inner.rect(SUNK[0] - .1, SUNK[3] - 2.0, .2, 1.0, 0, 2.2, '#6e2430');   // fire door onto the stair landing
        inner.box(SUNK[0] - .05, SUNK[1] - .05, SUNK[2], SUNK[1] + .05, hw - .1, hw, FRAME); inner.box(SUNK[0] - .05, SUNK[1], SUNK[0] + .05, SUNK[3], hw - .1, hw, FRAME);
        for (var lg = 0; lg < 4; lg++) lounger(inner, 4.2 + lg * 1.4, 10.6);
        inner.rect(4.2, 12.8, 5.2, .7, 0, .45, '#e7e1d6');   // water + towel bar
        // the court's stair up to grade (second exit), on the north wall
        // upper flight of the court stair (switchback beside the B2 flight), steel stringers, floating over the court
        for (var su = 0; su < 13; su++) inner.rect(SUNK[0] + 1.55 + su * .33, SUNK[3] - 2.0, .33, .92, (su + 1) * h / 13 - .18, .18, '#d9d4ca');
        inner.box(SUNK[0] + 1.55, SUNK[3] - 2.04, SUNK[0] + 1.55 + 13 * .33, SUNK[3] - 2.0, 0, h, '#4a4844'); 
      } else {
        // B2 · men: lockers, showers, baths, sauna, rest; the light well beside them (shared egress); filtration + boilers south
        plate(inner, 3.76, 3.2, 16.2 - 3.76, SUNK[1] - 3.2, tint); plate(inner, 3.76, SUNK[1], SUNK[0] - 3.76, SUNK[3] - SUNK[1], tint);
        plate(inner, 3.76, 3.2, 5.24, 3.8, dry); plate(inner, LX1, 0, 16.2 - LX1, 3.2, Z.plant);
        plate(inner, SUNK[0], SUNK[1], SUNK[2] - SUNK[0], SUNK[3] - SUNK[1], '#bdb9b0');   // light-well floor: stone, drained
        inner.rect(0, 7.5, 3.76, BAS[3] - 7.5, 0, hw, '#bdbab3');                                   // fire water tank (drawing)
        for (var wc = 0; wc < 2; wc++) { var wy = 3.3 + wc * 2.05; inner.rect(.3, wy + .4, .45, .6, 0, .45, '#ffffff'); inner.rect(2.6, wy + .3, .5, .5, 0, .85, '#ffffff'); wally(inner, wy + 1.98, 0, 3.76, hw); }
        wallx(inner, 3.76, 3.2, 7.5, hw); wally(inner, 3.2, LX1, 16.2, hw, '#cfcbc4');
        lockers(inner, 3.9, 6.5, 5.0, .5, 1.9); lockers(inner, 8.4, 3.35, .5, 3.0, 1.9); vanity(inner, 4.0, 3.35, 3.2, 'x', 4);
        wally(inner, 7.0, 3.76, 7.6, hw); wallx(inner, 9.0, 3.2, 5.8, hw);
        showers(inner, 9.4, 3.45, 11, .62, 'x', 'S');
        pool(inner, water, 10.4, 5.0, 3.8, 3.2); pool(inner, water, 14.6, 5.0, 1.4, 2.4);
        sauna(inner, light, 3.9, 10.3, 2.9, 3.3, 2.4, false);
        for (var lm = 0; lm < 3; lm++) lounger(inner, 7.1 + lm * .95, 10.5);
        // light well: wall + frosted glass to the bath, the shared egress stair up
        inner.box(SUNK[0], SUNK[1] - .08, SUNK[2], SUNK[1] + .08, 0, 1.3, '#e2ddd3'); inner.box(SUNK[0] - .08, SUNK[1], SUNK[0] + .08, SUNK[3] - 1.2, 0, 1.3, '#e2ddd3');
        glass.box(SUNK[0], SUNK[1] - .03, SUNK[2], SUNK[1] + .03, 1.3, hw, '#c7d4d8', { edge: false }); glass.box(SUNK[0] - .03, SUNK[1], SUNK[0] + .03, SUNK[3] - 1.2, 1.3, hw, '#c7d4d8', { edge: false });
        inner.box(SUNK[0] - .08, SUNK[3] - 1.2, SUNK[0] + .08, SUNK[3], 2.2, hw, '#e2ddd3'); inner.rect(SUNK[0] - .1, SUNK[3] - 1.1, .2, 1.0, 0, 2.2, '#6e2430');   // fire door to the stair
        inner.box(SUNK[0] - .05, SUNK[1] - .05, SUNK[2], SUNK[1] + .05, hw - .1, hw, FRAME);
        inner.rect(SUNK[0] + .2, SUNK[1] + .2, 3.6, 2.2, .03, .04, '#b9b4aa', { edge: false });   // gravel bed under the light well
        for (var su2 = 0; su2 < 12; su2++) inner.rect(SUNK[2] - .45 - su2 * .35, SUNK[3] - 1.0, .35, .95, 0, (su2 + 1) * h / 12, '#d9d4ca');
        inner.rect(SUNK[0], SUNK[3] - 2.0, 1.55, 1.95, h - .2, .2, '#d9d4ca'); inner.rect(SUNK[0] + .1, SUNK[3] - 1.9, .2, .2, 0, h - .2, '#4a4844');   // landing at B1 level
        inner.rect(SUNK[2] - .6, SUNK[1] + .3, .5, 2.4, 0, .9, '#7d8f6a');   // planter (bamboo screen)
        for (var bb = 0; bb < 5; bb++) inner.cyl(SUNK[2] - .35, SUNK[1] + .5 + bb * .45, .05, .9, 3.4 + (bb % 2) * .5, '#6f8a5a', 6);
        // machine room: filtration, boilers, buffer tanks
        [[8.0, .5], [9.6, .5], [11.2, .5]].forEach(function (q) { inner.cyl(q[0] + .55, q[1] + .9, .55, 0, 1.9, '#8e9aa0', 16); });
        inner.rect(13.0, .4, 1.6, 2.2, 0, 2.0, '#a9a8a2'); inner.rect(14.8, .4, 1.2, 2.2, 0, 2.0, '#a9a8a2');
        inner.rect(8.0, 2.4, 6.0, .12, 2.4, .12, '#c96f2c', { edge: false });
      }
      // retaining walls
      var c0 = BAS[0], c1 = BAS[2], d0 = BAS[1], d1 = BAS[3];
      skin.box(c0 - .3, d0 - .3, c1 + .3, d0, 0, hw, CONC); skin.box(c0 - .3, d1, c1 + .3, d1 + .3, 0, hw, CONC);
      skin.box(c0 - .3, d0, c0, d1, 0, hw, CONC); skin.box(c1, d0, c1 + .3, d1, 0, hw, CONC);
      if (!women) {   // the court's own walls (B2 + B1 height), so it reads as a light well in section
        skin.box(SUNK[2] - .02, SUNK[1], SUNK[2] + .25, SUNK[3], 0, hw, CONC);
      }
      return { inner: inner, skin: skin, glass: glass, water: water, light: light, site: site };
    }

    if (id === '1F') {
      // the ground: paving over the basement and the lot, open at the sunken court and the car lift
      cells(site, [LOT[0], LOT[1], LOT[2], LOT[3]], [[-TK, -TK, CAFE_E + TK, D + TK], SUNK, [LIFT[0], LIFT[1], LIFT[2], LIFT[3]]], -.3, -.02, PAVE);
      site.rect(CAFE_E + TK, LOT[1], LIFT[2] - CAFE_E - TK + .4, LIFT[1] - LOT[1], -.02, .025, ASPH, { edge: false });   // drive aisle to the lift
      site.rect(22.35, LOT[1] + .1, 1.85, 5.9, -.02, .12, '#b7c4a5');                                                // 조경 strip
      for (var sh2 = 0; sh2 < 5; sh2++) site.cyl(22.9 + (sh2 % 2) * .7, .1 + sh2 * 1.1, .38, .12, .75, '#7d8f6a', 10);
      // two outdoor stalls off the 6m road (drawing)
      site.rect(4.97, 9.65, 4.98, 5.0, -.02, .025, '#c9c6bf', { edge: false });
      [9.65, 12.15, 14.65].forEach(function (yy) { site.rect(4.97, yy - .04, 4.98, .08, .025, .01, '#ffffff', { edge: false }); });
      carX(site, 5.05, 9.95, 4.7, 1.85, '#d8d6d0'); carX(site, 5.05, 12.45, 4.7, 1.85, '#4f5a66');
      site.rect(8.95, 9.9, .12, 2.0, 0, .12, '#cfcbc4'); site.rect(8.95, 12.4, .12, 2.0, 0, .12, '#cfcbc4');
      // sunken court guard: metal posts, glass, a gap where the stair starts
      [[SUNK[0], SUNK[1], SUNK[2], SUNK[1] + .06], [SUNK[2] - .06, SUNK[1], SUNK[2], SUNK[3]], [SUNK[0], SUNK[3] - .06, 14.3, SUNK[3]], [SUNK[0], SUNK[1], SUNK[0] + .06, SUNK[3]]].forEach(function (r) {
        glass.box(r[0], r[1], r[2], r[3], .1, 1.1, '#9fb6bd', { edge: false }); site.box(r[0] - .02, r[1] - .02, r[2] + .02, r[3] + .02, 1.08, 1.14, FRAME);
      });
      site.box(SUNK[0] - .15, SUNK[1] - .15, SUNK[2] + .15, SUNK[1], -.02, .1, '#cfcbc4'); site.box(SUNK[2], SUNK[1] - .15, SUNK[2] + .15, SUNK[3] + .15, -.02, .1, '#cfcbc4');
      // the car lift: metal-panel box, shutter to the south
      var Lc = '#5d5c58';
      skin.box(LIFT[0], LIFT[1], LIFT[2], LIFT[1] + .2, 2.7, hw, Lc); skin.box(LIFT[0], LIFT[1], LIFT[0] + .2, LIFT[3], 0, hw, Lc);
      skin.box(LIFT[2] - .2, LIFT[1], LIFT[2], LIFT[3], 0, hw, Lc); skin.box(LIFT[0], LIFT[3] - .2, LIFT[2], LIFT[3], 0, hw, Lc);
      skin.box(LIFT[0], LIFT[1], LIFT[0] + .9, LIFT[1] + .2, 0, 2.7, Lc); skin.box(LIFT[2] - .9, LIFT[1], LIFT[2], LIFT[1] + .2, 0, 2.7, Lc);
      site.rect(LIFT[0] + .2, LIFT[1] + .2, LIFT[2] - LIFT[0] - .4, LIFT[3] - LIFT[1] - .4, -.02, .04, '#8d8b86');
      site.rect(LIFT[0] + .9, LIFT[1] - .05, LIFT[2] - LIFT[0] - 1.8, .06, 2.62, .08, '#3b3a36');
      // the café that is also the front desk
      plate(inner, 0, 0, CAFE_E, D, Z.cafe); plate(inner, 0, CY, LX0, 2.3, Z.circ);
      inner.box(-TK, -TK, CAFE_E + TK, D + TK, -.3, -.01, SLAB, { edge: false });
      core(inner, h, { open: true });
      wally(inner, 5.0, 0, SX, hw); glass.box(LX0 - .03, CY, LX0 + .03, 5.0, 0, 2.7, '#9fb6bd', { edge: false }); inner.box(LX0 - .05, CY, LX0 + .05, 5.0, 2.65, 2.75, FRAME);
      // kiosks (south wall of the hall), shoe lockers (north), the gate to the lift lobby
      inner.rect(.5, CY + .04, .6, .5, 0, 1.55, '#2b2c2e'); inner.rect(1.4, CY + .04, .6, .5, 0, 1.55, '#2b2c2e');
      light.rect(.57, CY + .52, .46, .03, .95, .5, '#dcd7ff', { edge: false }); light.rect(1.47, CY + .52, .46, .03, .95, .5, '#dcd7ff', { edge: false });
      lockers(inner, .35, 4.45, 2.6, .45, 1.15);
      inner.rect(3.4, CY - .06, .1, .1, 0, 1.0, '#9aa0a6'); inner.rect(4.65, CY - .06, .1, .1, 0, 1.0, '#9aa0a6'); glass.rect(3.5, CY - .03, 1.15, .04, .4, .6, '#9fb6bd', { edge: false });
      // counter + back bar + kitchen
      inner.rect(6.2, 5.3, 5.6, .75, 0, 1.05, '#b9bdc0'); inner.rect(6.2, 5.28, 5.6, .04, .1, .9, '#d3d6d8', { edge: false });
      inner.cyl(6.8, 6.45, .5, 0, 1.05, '#6e2430', 18);
      inner.rect(6.2, 6.25, 5.6, .5, 0, .9, '#fbfaf7'); inner.rect(7.8, 6.3, 2.4, .42, .9, .55, '#3a3936');
      plate(inner, 5.2, 6.9, 7.0, D - 6.9, '#e4e1da'); wally(inner, 6.9, 5.2, 12.2, 2.4, '#e7e1d6'); inner.rect(5.4, D - .7, 3.2, .6, 0, .9, '#c9ccce');
      // tables to the street (south), stools at the counter, a lounge to the west
      [[8.3, 1.2], [10.0, 1.2], [11.7, 1.2], [13.4, 1.2], [8.3, 3.0], [10.0, 3.0], [11.7, 3.0], [13.4, 3.0]].forEach(function (t) {
        inner.cyl(t[0], t[1], .38, 0, .74, '#f6f3ee', 16); inner.cyl(t[0] - .55, t[1], .17, 0, .45, '#6e7a3c', 10); inner.cyl(t[0] + .55, t[1], .17, 0, .45, '#6e7a3c', 10);
      });
      for (var st = 0; st < 6; st++) inner.cyl(6.6 + st * .95, 4.85, .17, 0, .72, '#3a3936', 10);
      plate(inner, .3, 5.4, 4.4, 3.5, '#c8c69a');
      // self kitchen (hostel standard: shared cooking) on the lounge's north wall
      inner.rect(2.5, 8.25, 2.1, .6, 0, .9, '#e7e1d6'); inner.rect(2.7, 8.35, .5, .4, .9, .02, '#9aa0a6', { edge: false }); inner.rect(3.5, 8.35, .8, .4, .9, .01, '#2b2b2b', { edge: false }); inner.rect(2.5, 8.75, 2.1, .1, 1.5, .7, '#e7e1d6');
      [[.4, 5.6], [.4, 7.9]].forEach(function (s) { inner.rect(s[0], s[1], 1.9, .8, 0, .42, '#2f4a3c'); inner.rect(s[0], s[1] + (s[1] > 7 ? .6 : 0), 1.9, .2, .42, .35, '#2f4a3c'); });
      inner.rect(2.6, 6.2, 1.0, .6, 0, .38, '#2b2b2b');
      [[13.0, 6.0], [13.0, 7.8]].forEach(function (t) { inner.rect(t[0], t[1], 1.6, .7, 0, 1.05, '#c49a6c'); });
      // ---- skin (granite + metal): solid core on the corner, a shop front to the street, the entrance on the 6m road
      face(skin, glass, 'S', 0, -TK, CAFE_E + TK, hw, [[1.2, 1.8, .4, 3.0], [3.5, 4.65, .1, 3.0, 'door'], [LX1 + .35, CAFE_E - .3, .08, 3.3, 'store']]);
      face(skin, glass, 'W', 0, -TK, D + TK, hw, [[2.85, 4.85, .05, 3.0, 'door'], [5.6, 8.8, .5, 3.0]]);
      face(skin, glass, 'N', D, -TK, CAFE_E + TK, hw, [[.6, 4.4, .6, 3.0], [5.6, 6.6, 1.4, 2.6], [12.2, 14.8, .6, 3.0]]);
      face(skin, glass, 'E', CAFE_E, -TK, D + TK, hw, [[.4, 4.6, .08, 3.3, 'store'], [5.9, 7.0, .05, 2.8, 'door'], [7.4, 8.8, .6, 3.0]]);
      // canopy at the entrance, and a slim one along the shop front
      skin.box(-1.6, 2.55, -TK, 5.15, 3.1, 3.22, FRAME); skin.box(LX1 + .2, -1.25, CAFE_E, -TK, 3.42, 3.5, FRAME);
      // pilotis under the upper floors: columns at the east edge, the soffit is the 2F slab
      [[-TK, TK], [4.35, 4.85], [D - TK, D + TK]].forEach(function (q) { skin.box(BW - TK, q[0], BW + TK, q[1], 0, h, WALL); });
      skin.box(CAFE_E + TK, -TK, BW + TK, D + TK, hw, h, WALL2, { edge: false });
      band(skin, D, h, 0, CAFE_E, {});
      return { inner: inner, skin: skin, glass: glass, water: water, light: light, site: site };
    }

    // ---------------- upper floors: one plate, one core, the WC stack (partitions ours)
    inner.box(-TK, -TK, BW + TK, D + TK, -.3, 0, SLAB);
    plate(inner, 0, 0, BW, D, Z.circ);
    core(inner, h, { open: true });
    var cab = id === '2F' || id === '3F' || id === '4F' || id === '5F';
    if (cab) {
      var wm = id === '2F' || id === '3F', tnt = wm ? Z.w : Z.m, dz = wm ? Z.wd : Z.md;
      // WC stack (2), the corridor up from the lobby, the main corridor east
      plate(inner, 0, CY, SX, 4.0, dz); wally(inner, 4.7, 0, SX, 2.4); wally(inner, 6.7, 0, SX, hw); wallx(inner, SX, CY, 3.2, hw); wallx(inner, SX, 4.1, 4.7, hw); wallx(inner, SX, 5.6, 6.7, hw);
      inner.rect(.3, 3.1, .45, .6, 0, .45, '#ffffff'); inner.rect(.3, 5.1, .45, .6, 0, .45, '#ffffff'); inner.rect(2.4, 3.0, .5, .45, 0, .85, '#ffffff'); inner.rect(2.4, 5.0, .5, .45, 0, .85, '#ffffff');
      plate(inner, SX + .3, CY + .1, BW - SX - .5, 1.0, '#c7c59c');                 // runner
      // six cabins on the south face, each with its own window
      for (var c = 0; c < 6; c++) cabin(inner, light, LX1 + c * 2.025, 0, 2.025, CY, tnt);
      // capsules: three columns of 4 × 2 tiers off two aisles
      plate(inner, LX0, 3.9, 13.95 - LX0, D - 3.9, tnt);
      capsCol(inner, light, LX0, 4.15, 4, 'E'); capsCol(inner, light, 8.35, 4.15, 4, 'W'); capsCol(inner, light, 10.55, 4.15, 4, 'E');
      wally(inner, 3.9, LX0, LX0 + .05, 2.4);
      // NW: wash + powder
      plate(inner, 0, 6.7, LX0, D - 6.7, dz);
      if (wm) vanity(inner, .3, D - .65, 4.3, 'x', 5);
      else {   // men's floors: 4 shower booths (more male guests and outside bath users), basins on the south side
        vanity(inner, .3, 6.85, 3.2, 'x', 3);
        for (var sb = 0; sb < 4; sb++) { var bxs = .2 + sb * 1.05; plate(inner, bxs, 8.05, 1.0, 1.0, '#cfd9dc'); inner.rect(bxs + .42, D - .12, .15, .05, 1.8, .12, '#9aa0a6', { edge: false }); wallx(inner, bxs, 8.05, D, 2.1, '#e9eef0', .03); }
        wallx(inner, .2 + 4 * 1.05, 8.05, D, 2.1, '#e9eef0', .03); glass.box(.2, 8.03, 4.4, 8.07, .05, 2.0, '#c7d4d8', { edge: false });
      }
      // east: lounge + lockers (+ powder on the women's floors)
      plate(inner, 14.0, 3.9, BW - 14.0, D - 3.9, dz);
      lockers(inner, 14.0, 4.2, .5, 4.7, 1.9); wallx(inner, 13.97, 4.0, D, hw, '#fbfaf7', .04);
      if (wm) { vanity(inner, BW - .6, 4.4, 4.2, 'y', 4); for (var ch = 0; ch < 4; ch++) inner.cyl(BW - 1.05, 4.9 + ch * 1.05, .2, 0, .45, '#e6d3b0', 12); inner.rect(15.0, 7.0, 2.2, .9, 0, .42, '#2f4a3c'); }
      else { lockers(inner, BW - .5, 4.2, .5, 4.7, 1.9); inner.rect(15.2, 5.4, 2.6, .9, 0, .42, '#2f4a3c'); inner.rect(15.2, 7.4, 2.6, .9, 0, .42, '#2f4a3c'); }
      wally(inner, 3.9, 14.0, 15.0, hw); wally(inner, 3.9, 16.0, BW, hw);
      // skin
      var cw = []; for (var k = 0; k < 6; k++) { var x0 = LX1 + k * 2.025; cw.push([x0 + .48, x0 + 1.545, .85, 2.35]); }
      face(skin, glass, 'S', 0, -TK, BW + TK, hw, [[1.2, 1.8, .4, 2.4], [3.55, 4.6, .85, 2.35]].concat(cw), { deep: .16 });
      face(skin, glass, 'N', D, -TK, BW + TK, hw, [[.5, 2.0, 1.0, 2.35], [2.6, 4.4, 1.0, 2.35], [7.3, 8.2, .6, 2.35], [12.9, 13.8, .6, 2.35], [14.9, 16.9, .6, 2.35], [17.3, 19.0, .6, 2.35]], { deep: .16 });
      face(skin, glass, 'W', 0, -TK, D + TK, hw, [[1.0, 1.7, .4, 2.4], [3.3, 4.2, 1.7, 2.35], [5.3, 6.2, 1.7, 2.35], [7.2, 8.7, 1.0, 2.35]], { deep: .16 });
      face(skin, glass, 'E', BW, -TK, D + TK, hw, [[.85, 1.85, .85, 2.35], [2.85, 3.75, .6, 2.35], [4.6, 6.2, .6, 2.35]].concat(wm ? [[6.6, 7.6, 0, 2.35, 'door'], [7.9, 8.8, .6, 2.35]] : [[7.0, 8.6, .6, 2.35]]), { deep: .16 });
      band(skin, D, h, 0, BW);
      if (wm) {   // the outdoor balcony over the car lift (drawing: 외부발코니, 2~3F)
        var bx0 = BW + TK, bx1 = 21.8, by0 = 5.3, by1 = 12.6;
        site.box(bx0, by0, bx1, by1, -.3, 0, SLAB); site.box(17.5, D + TK, bx0, by1, -.3, 0, SLAB);
        site.box(bx0, by0, bx1, by1, 0, .06, '#b49470', { edge: false }); site.box(17.5, D + TK, bx0, by1, 0, .06, '#b49470', { edge: false });
        [[bx1 - .05, by0, bx1, by1], [17.5, by1 - .05, bx1, by1], [bx0, by0, bx1, by0 + .05], [17.5, D + TK, 17.55, by1]].forEach(function (r) { glass.box(r[0], r[1], r[2], r[3], .06, 1.1, '#9fb6bd', { edge: false }); site.box(r[0] - .02, r[1] - .02, r[2] + .02, r[3] + .02, 1.08, 1.14, FRAME); });
        site.box(bx0, by0, bx1, by1, -.32, -.3, FRAME, { edge: false });
        for (var pl = 0; pl < 2; pl++) site.rect(20.6, 6.0 + pl * 3.0, .9, 1.6, .06, .5, '#7d8f6a');
      }
      return { inner: inner, skin: skin, glass: glass, water: water, light: light, site: site };
    }

    // ---------------- 6F · 7F: rooms
    var RW = (BW - LX1) / 5, RD = 3.9;
    plate(inner, 0, CY, SX, D - CY, Z.plant); wallx(inner, SX, CY, D, hw); inner.rect(.3, CY + .3, 2.6, .6, 0, 2.0, '#d8d5ce');   // linen + housekeeping
    plate(inner, SX + .2, RD + .15, BW - SX - .4, D - RD - .3, '#c7c59c');
    for (var r = 0; r < 5; r++) {
      var rx = LX1 + r * RW;
      room(inner, glass, light, rx, 0, RW, RD);
      if (r) wallx(inner, rx, 0, RD, hw);
      wally(inner, RD, rx, rx + RW - 1.05, hw); wally(inner, RD, rx + RW - .2, rx + RW, hw);
      inner.rect(rx + RW - 1.05, RD - .03, .85, .04, 0, 2.2, '#a7abaf', { edge: true });
    }
    wallx(inner, LX1, CY, RD, hw);
    var rwin = []; for (var q2 = 0; q2 < 5; q2++) { var rx0 = LX1 + q2 * RW; rwin.push([rx0 + .32, rx0 + RW - .32, .5, 2.55]); }
    face(skin, glass, 'S', 0, -TK, BW + TK, hw, [[1.2, 1.8, .4, 2.4], [3.55, 4.6, .85, 2.35]].concat(rwin), { deep: .16 });
    face(skin, glass, 'W', 0, -TK, D + TK, hw, [[1.0, 1.7, .4, 2.4]].concat(id === '6F' ? [[3.6, 4.6, 1.6, 2.35]] : []), { deep: .16 });
    face(skin, glass, 'E', BW, -TK, D + TK, hw, [[RD + .15, D - .2, .6, 2.4]], { deep: .16 });
    if (id === '6F') {
      face(skin, glass, 'N', D, -TK, BW + TK, hw, [[4.0, 5.9, .05, 2.5, 'door'], [7.4, 10.9, .5, 2.5], [11.4, 14.9, .5, 2.5], [15.4, 18.9, .5, 2.5]], { deep: .16 });
      for (var bn = 0; bn < 3; bn++) inner.rect(8.0 + bn * 4.0, D - .6, 2.4, .45, 0, .45, '#b98d5f');
      // the 5F roof becomes a guest terrace: timber deck, planters, glass rail
      var ty0 = D + TK, ty1 = 9.2 + TK;
      site.box(-TK, ty0, BW + TK, ty1, -.3, 0, SLAB); site.box(-TK, ty0, BW + TK, ty1 - .1, 0, .1, '#c9a77c');
      for (var tp = 0; tp < 5; tp++) { site.rect(.6 + tp * 3.9, ty1 - 1.0, 2.6, .7, .1, .5, '#d9d1c2'); site.rect(.7 + tp * 3.9, ty1 - .9, 2.4, .5, .6, .25, '#7d8f6a'); }
      for (var tc = 0; tc < 4; tc++) { site.cyl(2.6 + tc * 4.3, ty0 + 1.3, .3, .1, .82, '#f4f1ea', 14); site.cyl(2.0 + tc * 4.3, ty0 + 1.3, .2, .1, .5, '#6e7a3c', 10); site.cyl(3.2 + tc * 4.3, ty0 + 1.3, .2, .1, .5, '#6e7a3c', 10); }
      glass.box(-TK, ty1 - .06, BW + TK, ty1, .1, 1.2, '#9fb6bd', { edge: false }); site.box(-TK, ty1 - .08, BW + TK, ty1 + .02, 1.18, 1.24, FRAME);
      glass.box(-TK, ty0, -TK + .06, ty1, .1, 1.2, '#9fb6bd', { edge: false }); glass.box(BW + TK - .06, ty0, BW + TK, ty1, .1, 1.2, '#9fb6bd', { edge: false });
    } else {
      face(skin, glass, 'N', D, -TK, BW + TK, hw, [[8.0, 10.0, .8, 2.4], [12.4, 14.4, .8, 2.4], [16.8, 18.8, .8, 2.4]], { deep: .16 });
      // 6F roof strip: planted, not walked on
      var gy0 = D + TK, gy1 = 6.2 + TK;
      site.box(-TK, gy0, BW + TK, gy1, -.3, 0, SLAB); site.box(-TK, gy0, BW + TK, gy1, 0, .16, '#9aae86', { edge: false });
      skin.box(-TK, gy1 - .2, BW + TK, gy1, 0, .55, WALL); skin.box(-TK, gy1 - .22, BW + TK, gy1 + .02, .55, .6, FRAME);
    }
    band(skin, D, h, 0, BW);
    return { inner: inner, skin: skin, glass: glass, water: water, light: light, site: site };
  };

  /* ---------------------------------------------------------- showroom: the units at 1:1, floating above the site */
  B.SHOW_Y = 40;
  B.showroom = function () {
    var MB = W().MB, m = new MB(), gl = new MB(), lt = new MB();
    var SHELL = '#f5f2ec', LINE = '#d8c09a';
    m.box(-1.2, -2.2, 14.6, 6.2, -.45, 0, '#fbfaf7');
    m.box(-1.2, -2.2, 14.6, 6.2, -.47, -.45, '#16181d', { edge: false });
    // capsules: 3 wide × 2 tiers, open to the south (y = 0)
    var CW = 1.2, CD = 2.2, CH = 1.1, t = .05;
    for (var i = 0; i < 3; i++) for (var j = 0; j < 2; j++) {
      var x = i * CW, z = .15 + j * (CH + .02);
      m.box(x, 0, x + CW, CD, z, z + t, SHELL); m.box(x, 0, x + CW, CD, z + CH - t, z + CH, SHELL);
      m.box(x, 0, x + t, CD, z, z + CH, SHELL); m.box(x + CW - t, 0, x + CW, CD, z, z + CH, SHELL);
      m.box(x, CD - t, x + CW, CD, z, z + CH, SHELL);
      m.box(x + t, CD - t - .02, x + CW - t, CD - t, z + t, z + CH - t, LINE, { edge: false });
      m.box(x + t, .2, x + t + .01, CD - t, z + t, z + CH - t, LINE, { edge: false }); m.box(x + CW - t - .01, .2, x + CW - t, CD - t, z + t, z + CH - t, LINE, { edge: false });
      m.box(x + t, .2, x + CW - t, CD - t, z + CH - t - .01, z + CH - t, LINE, { edge: false });
      m.box(x, 0, x + .17, t, z, z + CH, SHELL); m.box(x + CW - .17, 0, x + CW, t, z, z + CH, SHELL);
      m.box(x + .17, 0, x + CW - .17, t, z + .93, z + CH, SHELL); m.box(x + .17, 0, x + CW - .17, t, z, z + .16, SHELL);
      m.box(x + t + .02, .25, x + CW - t - .02, CD - t - .02, z + t, z + t + .14, '#ffffff');
      m.box(x + .2, CD - .5, x + CW - .2, CD - .15, z + t + .14, z + t + .24, '#f0ece4');
      m.box(x + t + .05, .35, x + CW - t - .05, 1.2, z + t + .14, z + t + .18, (i + j) % 2 ? '#7a8442' : '#2f4a3c', { edge: false });
      lt.box(x + .3, CD - .2, x + CW - .3, CD - t - .02, z + CH - .2, z + CH - .14, '#ffd49a', { edge: false });
      lt.box(x + t + .02, CD - t - .03, x + CW - t - .02, CD - t - .02, z + .3, z + CH - .3, '#ffcf8a', { edge: false });
      if (i === 2 && j === 1) m.box(x + .17, -.03, x + CW - .17, 0, z + .5, z + .93, '#d6d0c4');
      m.box(x + CW - .32, -.01, x + CW - .22, 0, z + .5, z + .6, '#9aa0a6', { edge: false });
    }
    [1.2, 2.4].forEach(function (lx) { m.box(lx - .26, -.38, lx - .23, -.35, 0, 1.4, '#9aa0a6', { edge: false }); m.box(lx + .23, -.38, lx + .26, -.35, 0, 1.4, '#9aa0a6', { edge: false }); for (var r = 1; r < 5; r++) m.box(lx - .26, -.38, lx + .26, -.35, r * .28 - .02, r * .28 + .02, '#9aa0a6', { edge: false }); });
    m.box(0, -1.0, 3.6, 0, 0, .01, '#c7c59c', { edge: false });
    // cabin 1.9 × 2.5: window wall north (the facade), door wall south cut away, east wall cut low
    var X0 = 4.6, CWd = 1.9, CDd = 2.5, CHt = 2.1;
    m.box(X0, 0, X0 + CWd, CDd, 0, .04, '#c9a77c');
    m.box(X0 - .06, 0, X0, CDd, 0, CHt, '#f1ece3'); m.box(X0, CDd, X0 + CWd, CDd + .06, 0, .9, '#f1ece3'); m.box(X0, CDd, X0 + CWd, CDd + .06, 1.9, CHt, '#f1ece3');
    gl.box(X0 + .1, CDd + .01, X0 + CWd - .1, CDd + .05, .9, 1.9, '#9fb6bd', { edge: false }); m.box(X0 + .08, CDd - .02, X0 + CWd - .08, CDd + .08, .86, .9, '#3b3a36', { edge: false });
    m.box(X0 + CWd, 0, X0 + CWd + .06, CDd + .06, 0, 1.0, '#f1ece3');
    m.box(X0 + .05, CDd - 1.05, X0 + CWd - .05, CDd - .05, .04, .42, '#e5d6bd'); m.box(X0 + .08, CDd - 1.02, X0 + CWd - .08, CDd - .08, .42, .58, '#ffffff');
    m.box(X0 + .1, CDd - 1.0, X0 + .9, CDd - .1, .58, .62, '#6e7a3c', { edge: false }); m.box(X0 + 1.4, CDd - .95, X0 + CWd - .12, CDd - .15, .58, .74, '#f0ece4');
    m.box(X0 + .05, .1, X0 + .55, .6, .04, 1.9, '#b98d5f');
    m.box(X0 + 1.0, .05, X0 + 1.85, .35, .75, .79, '#b98d5f');
    lt.box(X0 + .2, CDd - .02, X0 + CWd - .2, CDd, 1.95, 1.99, '#ffd49a', { edge: false });
    m.box(X0 + CWd - .8, -.75, X0 + CWd - .76, 0, 0, 2.0, '#d6d0c4');
    // room 2.4 × 3.9: window south, bed across it, bath pod by the door, storage wall
    var RX = 8.2, RW = 2.4, RD = 3.9, WH = 2.4;
    m.box(RX, 0, RX + RW, RD, 0, .04, '#d9c3a0');
    m.box(RX - .08, 0, RX, RD, 0, WH, '#f1ece3'); m.box(RX + RW, 0, RX + RW + .08, RD + .08, 0, WH, '#f1ece3');
    m.box(RX - .08, -.08, RX + RW + .08, 0, 0, .5, '#f1ece3'); gl.box(RX, -.06, RX + RW, -.02, .5, WH, '#9fb6bd', { edge: false });
    m.box(RX - .08, -.08, RX + RW + .08, 0, WH - .05, WH, '#3b3a36', { edge: false }); m.box(RX + 1.18, -.08, RX + 1.22, 0, .5, WH, '#3b3a36', { edge: false });
    m.box(RX - .08, RD, RX + .55, RD + .08, 0, WH, '#f1ece3'); m.box(RX + 1.4, RD, RX + RW + .08, RD + .08, 0, WH, '#f1ece3');
    m.box(RX + .55, RD + .02, RX + 1.4, RD + .06, 0, 2.1, '#a7abaf');
    m.box(RX + .05, .1, RX + RW - .2, 1.6, .04, .34, '#cbb08a'); m.box(RX + .08, .13, RX + RW - .23, 1.57, .34, .56, '#ffffff');
    m.box(RX + .12, .9, RX + RW - .7, 1.52, .56, .61, '#6e7a3c', { edge: false }); m.box(RX + RW - .55, .18, RX + RW - .25, 1.52, .56, .7, '#f4f1ea');
    m.box(RX + RW - .22, .12, RX + RW - .12, 1.58, .04, 1.2, '#2f4a3c');
    lt.box(RX + RW - .24, .2, RX + RW - .22, 1.5, 1.2, 1.24, '#ffd49a', { edge: false });
    m.box(RX + RW - 1.0, RD - 1.6, RX + RW - .08, RD - .05, .04, WH, '#e6eef0'); gl.box(RX + RW - 1.03, RD - 1.5, RX + RW - 1.0, RD - .5, .1, 2.2, '#9fb6bd', { edge: false });
    m.box(RX + RW - .8, RD - .6, RX + RW - .4, RD - .1, .04, .45, '#ffffff'); m.box(RX + RW - .85, RD - 1.5, RX + RW - .3, RD - 1.0, .04, .08, '#cfd6d8');
    m.box(RX + .02, 1.75, RX + .38, RD - .05, .04, 2.2, '#b98d5f');
    m.box(RX + .38, 2.1, RX + .4, 2.6, .9, 1.5, '#6e2430', { edge: false });
    m.cyl(RX + .3, 1.75, .09, .55, .85, '#f3e7cf', 10);
    m.box(RX + .3, -1.6, RX + 2.1, -.2, 0, .01, '#c7c59c', { edge: false });
    return { m: m, gl: gl, lt: lt };
  };

  /* the main roof: on the 7F plate, a parapet to 22.95m, the stair + lift penthouse (옥탑), plant */
  B.ROOF_D = 5.1;
  B.roof = function () {
    var MB = W().MB, r = new MB(), D = B.ROOF_D, P = 1.05;
    r.box(-TK, -TK, BW + TK, D + TK, -.3, 0, '#e9e4d9');
    r.box(-TK, -TK, BW + TK, 0, 0, P, WALL); r.box(-TK, D, BW + TK, D + TK, 0, P, WALL); r.box(-TK, 0, 0, D, 0, P, WALL); r.box(BW, 0, BW + TK, D, 0, P, WALL);
    r.box(-TK - .02, -TK - .02, BW + TK + .02, D + TK + .02, P, P + .05, FRAME, { edge: false });
    r.box(-TK, -TK, LX1 + .2, CY + .2, 0, 3.0, WALL2);                                   // 옥탑: stair + lift overrun
    r.box(-TK - .03, -TK - .03, LX1 + .23, CY + .23, 3.0, 3.06, FRAME, { edge: false });
    r.box(3.4, CY + .2, 4.4, CY + .24, 0, 2.2, FRAME);                                    // roof door
    for (var i = 0; i < 6; i++) r.rect(9.0 + (i % 3) * 2.8, .8 + Math.floor(i / 3) * 1.9, 1.6, .9, 0, 1.1, '#cfd2d3');
    r.rect(.6, CY + 1.0, 6.4, 1.2, 0, .06, '#c2c9b5', { edge: false });
    return r;
  };

  /* the vertical blade sign on the corner of the two roads, burgundy with the name in white */
  B.sign = function () {
    var c = document.createElement('canvas'); c.width = 128; c.height = 1024; var g = c.getContext('2d');
    g.fillStyle = '#6e2430'; g.fillRect(0, 0, 128, 1024);
    g.fillStyle = '#f6efe6'; g.textAlign = 'center'; g.textBaseline = 'middle';
    g.font = '700 58px PR, sans-serif';
    g.font = '700 50px PR, sans-serif'; 'HOTEL AT'.split('').forEach(function (ch, i) { g.fillText(ch, 64, 52 + i * 58); });
    g.font = '700 50px PR, sans-serif'; 'YEOKSAM'.split('').forEach(function (ch, i) { g.fillText(ch, 64, 560 + i * 62); });
    var tex = new T.CanvasTexture(c); tex.encoding = T.sRGBEncoding; tex.anisotropy = 4;
    var face = new T.MeshLambertMaterial({ map: tex, emissive: 0xffffff, emissiveMap: tex, emissiveIntensity: 0, transparent: true });
    var side = new T.MeshLambertMaterial({ color: 0x5a1d27, transparent: true });
    var m = new T.Mesh(new T.BoxGeometry(.9, 8.0, .16), [side, side, side, side, face, face]);
    m.position.set(-TK - .45 - .05, 4.6 + 4.0, -.9); m.castShadow = true;
    m.userData.face = face;
    m.onBeforeRender = function () { face.emissiveIntensity = window.World.S.night * 1.5; };
    return m;
  };

  /* the guest's routes (plan x, world height, plan y) */
  B.paths = function () {
    var F3 = 6.9 + .9, BB = -3.9 + .9;
    return {
      capsule: [[-5.5, .9, 3.85], [-.8, .9, 3.85], [1.2, .9, 3.6], [3.0, .9, 3.4], [4.05, .9, 2.9], [4.05, .9, 1.35], [5.6, .9, 1.35], [5.6, F3, 1.35]],
      bath: [[5.6, F3, 1.35], [5.6, BB, 1.35], [4.05, BB, 1.4], [4.05, BB, 3.2], [3.6, BB, 4.4], [5.0, BB, 6.4], [6.6, BB, 7.4], [8.2, BB, 7.6], [11.3, BB, 7.6], [11.3, BB, 5.2]]
    };
  };
  B.devices = function () {
    var FL = window.World.FL;
    var d = [[.8, 1.3, CY + .3, 2], [1.7, 1.3, CY + .3, 2], [4.05, 1.1, CY, 2]];
    FL.forEach(function (f, i) { d.push([4.6, f.y + 1.4, 2.0, i]); });
    [3, 4, 5, 6].forEach(function (lv) { for (var c = 0; c < 6; c++) d.push([LX1 + c * 2.025 + 1.6, FL[lv].y + 1.3, CY, lv]); });
    var RW = (BW - LX1) / 5;
    [7, 8].forEach(function (lv) { for (var r = 0; r < 5; r++) d.push([LX1 + r * RW + RW - .6, FL[lv].y + 1.3, 3.9, lv]); });
    return d;
  };

  /* labels that belong to the building */
  B.labels = function (Wd) {
    var L = Wd.label, FL = Wd.FL;
    L({ p: [11.6, 1, 7.1], t: '역삼동 604-10', sub: '논현로105길 42 · 대지 396.3㎡', cls: 'site', key: 'pin', pri: 1, w: 310 });
    L({ p: [11.6, .3, -4.0], t: '25.3m · 8m 도로', cls: 'dim', key: 'dims', pri: 3, w: 170 });
    L({ p: [-5.2, .3, 7.1], t: '15.7m · 6m 도로', cls: 'dim', key: 'dims', pri: 3, w: 170 });
    L({ p: [BW + 2.2, 11.5, -.6], t: '22.95m', cls: 'dim', key: 'hdims', pri: 3, w: 100 });
    L({ p: [9.7, 23.9, -1.6], t: '19.6m', cls: 'dim', key: 'hdims', pri: 3, w: 90 });
    var FT = [['B2', '남성 대욕장 · 기계실 · 주차', 'm'], ['B1', '여성 대욕장 · 기계식 주차', 'w'], ['1F', '카페 겸 프런트 · 차량 진입', 'c'], ['2F', '여성 캡슐 24 · 캐빈 6', 'w'], ['3F', '여성 캡슐 24 · 캐빈 6', 'w'], ['4F', '남성 캡슐 24 · 캐빈 6', 'm'], ['5F', '남성 캡슐 24 · 캐빈 6', 'm'], ['6F', '객실 5 · 테라스', 'r'], ['7F', '객실 5', 'r']];
    FT.forEach(function (t, i) { L({ p: [-4.6, FL[i].y + .6, 4.6], t: t[0], sub: t[1], cls: 'tag ' + t[2], key: 'ftag', lv: i, pri: 4, w: 360 }); });
    // section (cut at x = 12.5, looking west)
    FL.forEach(function (f) { L({ p: [12.5, f.y + f.h / 2, -2.2], t: f.id, cls: 'dim', key: 'sdims', pri: 5, w: 60 }); });
    L({ p: [12.5, 17.8, 8.4], t: '6층 북측 3.0m 후퇴 · 테라스', cls: 'pt', key: 'sdims', pri: 6, w: 280 });
    L({ p: [12.5, 20.8, 6.6], t: '7층 4.1m 후퇴', cls: 'pt', key: 'sdims', pri: 6, w: 160 });
    L({ p: [12.5, -2.0, 11.5], t: '선큰 · 하늘로 열린 빛 우물', cls: 'pt', key: 'sdims', pri: 6, w: 280 });
    L({ p: [12.5, 23.5, 1.3], t: '최고 높이 22.95m', cls: 'pt', key: 'sdims', pri: 4, w: 190 });
    // zone tags per floor (shown when that floor is in focus)
    var zt = function (lv, x, y, z, t, sub, cls, pri, ww) { L({ p: [x, FL[lv].y + z, y], t: t, sub: sub, cls: 'tag ' + (cls || ''), key: 'zt', lv: lv, pri: pri || 8, w: ww || (t.length + (sub ? sub.length : 0)) * 19 + 50, onlyFloor: lv }); };
    // B1
    zt(1, 11.3, 5.2, 1.0, '온탕', '', 'w', 3); zt(1, 14.9, 4.4, 1.0, '열탕', '', 'w', 6); zt(1, 14.6, 6.9, 1.0, '냉탕', '', 'w', 6);
    zt(1, 1.7, 12.0, 2.8, '건식 사우나', '', 'w', 5); zt(1, 10.5, .7, 1.4, '좌식 샤워', '20석', 'w', 4); zt(1, 3.6, 5.2, 2.2, '탈의 · 파우더', '라커 약 60', 'w', 4);
    zt(1, 6.6, 11.5, 1.4, '휴게', '선큰 쪽 반투명 유리', 'w', 7); zt(1, 1.5, 8.7, 2.2, '화장실', '3칸', 'w', 8); zt(1, 19.8, 6.6, 1.8, '기계식 주차', '카리프트 · 순환식', 'c', 5); zt(1, 10.6, 12.6, 2.6, '선큰 계단', '2차 피난', 'c', 9); zt(1, 1.6, 1.4, 2.8, '계단 · 승강기', '', 'c', 12);
    // B2
    zt(0, 12.3, 6.6, 1.0, '온탕', '', 'm', 3); zt(0, 15.3, 6.2, 1.0, '냉탕', '', 'm', 7); zt(0, 5.3, 11.9, 2.8, '사우나', '', 'm', 5); zt(0, 12.4, 3.8, 1.4, '좌식 샤워', '11석', 'm', 4);
    zt(0, 6.0, 5.0, 2.0, '탈의실', '라커 약 40', 'm', 4); zt(0, 13.1, 11.4, 1.2, '선큰', '채광 · 공용 피난', 'c', 4); zt(0, 11.5, 1.6, 2.4, '기계실', '여과 · 보일러', 'c', 2);
    zt(0, 1.9, 10.6, 3.4, '소화수조', '', 'c', 10); zt(0, 19.8, 6.6, 1.8, '기계식 주차', '', 'c', 7);
    // 1F
    zt(2, 10.9, 2.2, 1.6, '카페 좌석', '약 30석', 'c', 5); zt(2, 9.0, 5.7, 1.6, '카페 겸 프런트', '', 'hot', 3); zt(2, 1.4, 6.6, 1.2, '라운지', '교류 공간', 'c', 7); zt(2, 3.5, 8.5, 1.6, '셀프 키친', '공용 취사', 'c', 6);
    zt(2, 1.2, 3.1, 2.0, '키오스크', '2대', 'c', 4); zt(2, 4.05, 2.4, 1.6, '게이트', '', 'c', 6); zt(2, -2.6, 3.85, 1.0, '입구', '6m 도로', 'hot', 2);
    zt(2, 19.6, 9.5, 2.4, '카리프트', 'B1 · B2 주차', 'c', 5); zt(2, 17.3, 1.2, .6, '차량 진입', '8m 도로', 'c', 6); zt(2, 7.4, 12.2, 1.6, '지상 주차 2', '', 'c', 8); zt(2, 13.1, 11.5, .9, '선큰', '', 'c', 7);
    // capsule floors
    [3, 4, 5, 6].forEach(function (lv) {
      var w = lv < 5, c = w ? 'w' : 'm';
      zt(lv, 9.5, 6.6, 2.6, '2단 캡슐', '24', c, 3); zt(lv, 13.3, 1.35, 2.4, '캐빈 6', '창 하나씩', c, 4); zt(lv, 16.7, 6.6, 2.2, w ? '파우더 · 라커 · 라운지' : '라커 · 라운지', '', c, 5);
      zt(lv, 2.3, 8.0, 2.0, w ? '세면' : '샤워 부스 4 · 세면', '', c, w ? 7 : 4); zt(lv, 1.6, 4.7, 2.2, '화장실', '', c, 8);
      if (w) zt(lv, 20.6, 9.0, 1.2, '외부 발코니', '', 'c', 6);
    });
    // room floors
    var RW = (BW - LX1) / 5;
    [7, 8].forEach(function (lv) { for (var k = 0; k < 5; k++) zt(lv, LX1 + k * RW + RW / 2, 1.9, 2.9, (lv - 1) + '0' + (k + 1), '', 'r', 6, 62); });
    zt(7, 9.7, 7.6, 1.2, '투숙객 테라스', '5층 지붕', 'c', 4); zt(7, 11.0, 5.0, 2.4, '복도 라운지', '', 'c', 8); zt(8, 11.0, 4.5, 2.4, '복도', '', 'c', 9);
    zt(7, 1.6, 4.4, 2.2, '린넨', '', 'c', 10);
    // showroom labels
    var SY = B.SHOW_Y, sl = function (x, y, z, t, sub, cls, key, pri, w) { L({ p: [x, SY + z, y], t: t, sub: sub, cls: cls || 'tag', key: key, pri: pri || 2, w: w || (t.length + (sub || '').length) * 17 + 70 }); };
    sl(1.8, -.4, 2.75, '캡슐 1.2 × 1.1 × 2.2m', '2단', 'tag w', 'cdim', 1);
    sl(1.8, 1.1, .05, '블라인드 · 조명 · 콘센트', '', 'pt', 'cdim', 3);
    sl(5.55, 1.25, 2.55, '캐빈 1.9 × 2.5 × 2.1m', '잠금문 · 수납 · 창', 'tag w', 'cdim', 2);
    sl(4.8, -.9, .2, '높이 2.1m · 서서 움직임', '', 'pt', 'cdim', 3);
    sl(9.4, -.6, .25, '2.4m', '', 'dim', 'rdim', 1, 80); sl(10.95, 1.95, .25, '3.9m', '', 'dim', 'rdim', 1, 80);
    sl(9.3, .85, 1.0, '침대 1.5 × 2.0m', '창가 가로', 'tag r', 'rdim', 2); sl(10.1, 3.1, 2.7, '욕실', '변기 · 샤워', 'tag r', 'rdim', 3);
    sl(8.4, 2.8, 2.5, '수납 벽', '깊이 0.36m', 'tag r', 'rdim', 3); sl(9.2, 4.2, 2.4, '카드키 도어락', '', 'pt', 'rdim', 4);
    // devices
    var dl = function (x, y, z, t, sub, pri, lv) { L({ p: [x, z, y], t: t, sub: sub, cls: 'tag', key: 'dev', lv: lv, pri: pri || 3, w: (t.length + (sub || '').length) * 19 + 60 }); };
    dl(1.2, CY + .3, 2.4, '키오스크', 'VKIOSK · 1분 체크인', 1, 2); dl(4.05, CY, 2.0, '게이트', '카드키', 2, 2); dl(4.6, 2.0, FL[4].y + 2.4, '층 출입', '성별 카드키', 2, 4); dl(LX1 + 2 * RW, 3.9, FL[7].y + 2.6, '도어락', 'Keytech', 3, 7);
    dl(LX1 + 3 * 2.025 + 1.6, CY, FL[3].y + 2.2, '캐빈 도어락', '', 4, 3);
    // guest route tags
    var pl = function (x, y, z, t, key, pri) { L({ p: [x, z, y], t: t, cls: 'pt', key: key, pri: pri || 4, w: t.length * 18 + 30 }); };
    pl(-5.5, 3.85, .9, '도착 · 6m 도로', 'path', 3); pl(5.6, 1.35, 6.0, '승강기 → 캡슐 층', 'path', 3);
    pl(11.3, 5.2, -3.4, 'B1 대욕장', 'path2', 3);
  };
})();
/* deck: scaling, navigation, HUD, transitions, content animation. Scenes come from scenes.js (window.SCENES). */
(function () {
  'use strict';
  var D = window.DECK = { i: -1, scale: 1, clear: null, curId: '', shot: /[?&]shot/.test(location.search) };
  var $ = function (s, r) { return (r || document).querySelector(s); };
  var deck = $('#deck'), sceneHost = $('#scene'), SC, ACTS;

  function fit() {
    var k = Math.min(window.innerWidth / 1920, window.innerHeight / 1080);
    D.scale = k; deck.style.setProperty('--s', k);
    // the stage is 1920×1080; the window may be wider or taller. Backgrounds and HUD bleed into that margin.
    deck.style.setProperty('--px', Math.max(0, (window.innerWidth / k - 1920) / 2).toFixed(1) + 'px');
    deck.style.setProperty('--py', Math.max(0, (window.innerHeight / k - 1080) / 2).toFixed(1) + 'px');
  }
  window.addEventListener('resize', fit); fit();

  /* ------------------------------------------------ HUD widgets used by the world */
  var needle, scI, scT, lastSc = '';
  D.compass = function (deg) { if (!needle) needle = $('#needle'); needle.setAttribute('transform', 'rotate(' + deg.toFixed(1) + ')'); };
  D.scalebar = function (mppScreen) {
    var mpp = mppScreen * D.scale / window.innerHeight;   // metres per deck pixel (arg = metres visible vertically)
    var nice = [1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000], m = nice[0];
    for (var i = 0; i < nice.length; i++) { if (nice[i] / mpp <= 190) m = nice[i]; }
    var px = Math.round(m / mpp), key = m + ':' + px;
    if (key === lastSc) return; lastSc = key;
    if (!scI) { scI = $('#scale-i'); scT = $('#scale-t'); }
    scI.style.width = px + 'px'; scT.textContent = m >= 1000 ? (m / 1000) + 'km' : m + 'm';
  };

  /* ------------------------------------------------ count-up + entrance */
  function countUp(el, delay) {
    var raw = el.getAttribute('data-n'); if (!raw) return;
    var dec = (raw.split('.')[1] || '').length, comma = raw.indexOf(',') >= 0, to = parseFloat(raw.replace(/,/g, '')), o = { v: 0 };
    var fmt = function (v) { var s = v.toFixed(dec); if (comma) s = s.replace(/\B(?=(\d{3})+(?!\d))/g, ','); return s; };
    var txt = el.firstChild; if (!txt || txt.nodeType !== 3) { txt = document.createTextNode(''); el.insertBefore(txt, el.firstChild); }
    txt.nodeValue = fmt(0);
    gsap.to(o, { v: to, duration: 1.4, delay: delay, ease: 'power2.out', onUpdate: function () { txt.nodeValue = fmt(o.v); } });
  }
  // typesetting: a line never starts with a middle dot, a unit or a lone short word
  function glue(root) {
    var w = document.createTreeWalker(root, NodeFilter.SHOW_TEXT), n;
    while ((n = w.nextNode())) {
      var v = n.nodeValue, v2 = v.replace(/ ·/g, '\u00a0·').replace(/ (−?\d[\d.,]*%)/g, '\u00a0$1').replace(/ (\S{1,2})$/, '\u00a0$1');
      if (v2 !== v) n.nodeValue = v2;
    }
  }
  function enter(root, d0) {
    d0 = d0 || 0;
    var chars = root.querySelectorAll('.ch');
    if (chars.length) gsap.from(chars, { yPercent: 70, opacity: 0, duration: .8, ease: 'power3.out', stagger: .018, delay: d0 });
    var items = root.querySelectorAll('[data-a]');
    gsap.from(items, { y: 26, opacity: 0, duration: .75, ease: 'power3.out', stagger: .06, delay: d0 + .15 });
    root.querySelectorAll('[data-n]').forEach(function (el, i) { countUp(el, d0 + .3 + i * .05); });
    root.querySelectorAll('.hb-x').forEach(function (el, i) { gsap.from(el, { scaleX: 0, duration: 1.1, ease: 'power3.out', delay: d0 + .35 + i * .07 }); });
    root.querySelectorAll('.vb-x').forEach(function (el, i) { gsap.from(el, { scaleY: 0, duration: 1.1, ease: 'power3.out', delay: d0 + .35 + i * .07 }); });
    root.querySelectorAll('[data-w]').forEach(function (el, i) { gsap.from(el, { width: 0, duration: 1.1, ease: 'power3.out', delay: d0 + .4 + i * .05 }); });
    root.querySelectorAll('.ph img').forEach(function (el) { gsap.fromTo(el, { scale: 1.12 }, { scale: 1, duration: 2.4, ease: 'power2.out', delay: d0 }); });
  }
  D.split = function (s) {   // wrap characters for the title animation, keeping words together
    return s.split(/(<br>)/).map(function (part) {
      if (part === '<br>') return part;
      return part.split(' ').map(function (w) { if (/^[A-Za-z][A-Za-z.&\-]*$/.test(w)) return '<span class="ch">' + w + '</span>';   // Latin words move as one, so their kerning survives
        return '<span style="white-space:nowrap">' + Array.from(w).map(function (c) { return '<span class="ch">' + c + '</span>'; }).join('') + '</span>'; }).join('<span class="ch"> </span>');
    }).join('');
  };

  /* ------------------------------------------------ the cut (between acts) */
  function cut(done) {
    var bars = deck.querySelectorAll('#cut i'), line = $('#cut b');
    var tl = gsap.timeline();
    tl.set(bars, { transformOrigin: '50% 100%' }).to(line, { scaleX: 1, duration: .35, ease: 'power2.inOut' })
      .to(bars, { scaleY: 1, duration: .38, ease: 'power3.in', stagger: .05 }, .15)
      .add(done)
      .set(bars, { transformOrigin: '50% 0%' })
      .to(line, { scaleX: 0, transformOrigin: '100% 50%', duration: .3 }, '+=.05')
      .to(bars, { scaleY: 0, duration: .5, ease: 'power3.out', stagger: .05 }, '<')
      .set(line, { transformOrigin: '0% 50%' });
  }

  /* ------------------------------------------------ go to a scene */
  var curEl = null, busy = 0;
  function show(i, o) {
    o = o || {};
    if (i < 0 || i >= SC.length) return;
    var prev = D.i, s = SC[i]; D.i = i; D.curId = s.id;
    var act = s.act;
    var crossAct = prev >= 0 && SC[prev].act !== act && !o.instant;
    var swap = function () {
      // DOM
      if (curEl) { var old = curEl, fd = o.instant ? 0 : crossAct ? .5 : .35; sceneHost.querySelectorAll('section.sc').forEach(function (s) { if (s !== old && s.parentNode) { gsap.killTweensOf(s); s.remove(); } }); gsap.killTweensOf(old); gsap.to(old, { opacity: 0, duration: fd, ease: 'power1.out', onComplete: function () { old.remove(); } }); setTimeout(function () { if (old.parentNode && old !== curEl) old.remove(); }, fd * 1000 + 250); }
      var el = document.createElement('section'); el.className = 'sc ' + (s.cls || ''); el.setAttribute('aria-label', s.menu);
      el.innerHTML = typeof s.html === 'function' ? s.html() : (s.html || '');
      glue(el);
      sceneHost.appendChild(el); curEl = el;
      D.clear = s.clear || (s.map === false ? [0, 0, 1920, 1080] : null);
      deck.classList.toggle('dark', !!s.dark);
      var showMapUI = s.map !== false;
      $('#compass').style.opacity = showMapUI ? 1 : 0; $('#scale').style.opacity = showMapUI ? 1 : 0;
      $('#osm').style.opacity = s.osm ? 1 : 0;
      if (!o.instant && !D.shot) enter(el, crossAct ? .45 : .25);
      if (s.after) s.after(el);
    };
    // world
    var w = s.w || {};
    window.World.go(w, { instant: !!o.instant, dur: s.dur || (prev >= 0 && Math.abs(prev - i) > 1 ? 2.8 : 2.4) });
    // one continuous shot: no curtain between chapters, the old page dissolves while the camera keeps flying
    swap();
    // HUD
    ACTS.forEach(function (a, k) { a.btn.classList.toggle('on', a.key === act); });
    $('#cnt-i').textContent = i + 1; $('#bar-i').style.width = ((i + 1) / SC.length * 100) + '%';
    deck.querySelectorAll('#menu-in button[data-i]').forEach(function (b) { b.classList.toggle('on', +b.getAttribute('data-i') === i); });
    if (history.replaceState) history.replaceState(null, '', '#' + (i + 1));
    if (i > 0) gsap.to('#hint', { opacity: 0, duration: .6 });
  }
  D.go = show;
  D.next = function () { if (D.i < SC.length - 1) show(D.i + 1); };
  D.prev = function () { if (D.i > 0) show(D.i - 1); };

  /* ------------------------------------------------ menu, keys, clicks */
  function buildChrome() {
    var acts = $('#acts'), menu = $('#menu-in'), seen = {};
    ACTS = window.ACTS.map(function (a) {
      var b = document.createElement('button'); b.type = 'button'; b.innerHTML = '<i>' + a.no + '</i>' + a.t;
      b.addEventListener('click', function () { var k = SC.findIndex(function (s) { return s.act === a.key; }); show(k); });
      acts.appendChild(b);
      var col = document.createElement('div'); col.className = 'menu-act'; col.innerHTML = '<h4><i>' + a.no + '</i>' + a.t + '</h4>';
      SC.forEach(function (s, i) { if (s.act !== a.key) return; var mb = document.createElement('button'); mb.type = 'button'; mb.setAttribute('data-i', i); mb.innerHTML = '<i>' + String(i + 1).padStart(2, '0') + '</i>' + s.menu; mb.addEventListener('click', function () { toggleMenu(false); show(i); }); col.appendChild(mb); });
      menu.appendChild(col);
      return { key: a.key, btn: b };
    });
    $('#cnt-n').textContent = SC.length;
    $('#btn-next').addEventListener('click', D.next); $('#btn-prev').addEventListener('click', D.prev);
    $('#btn-menu').addEventListener('click', function () { toggleMenu(); });
    $('#btn-home').addEventListener('click', function () { show(0); });
    $('#btn-full').addEventListener('click', full);
    document.addEventListener('keydown', function (e) {
      if (e.metaKey || e.ctrlKey || e.altKey) return;
      var k = e.key;
      if (k === 'ArrowRight' || k === 'PageDown' || k === ' ' || k === 'Enter') { e.preventDefault(); D.next(); }
      else if (k === 'ArrowLeft' || k === 'PageUp' || k === 'Backspace') { e.preventDefault(); D.prev(); }
      else if (k === 'Home') show(0); else if (k === 'End') show(SC.length - 1);
      else if (k === 'm' || k === 'M') toggleMenu(); else if (k === 'f' || k === 'F') full();
      else if (k === 'Escape') toggleMenu(false);
    });
    // click on empty canvas area advances; ignore clicks on controls/content
    document.addEventListener('click', function (e) {
      if (!started) return;
      if (e.target.closest('button, a, .hud, #menu, .card, table, .ph')) return;
      var x = e.clientX / window.innerWidth; if (x < .18) D.prev(); else D.next();
    });
    var tx = null; document.addEventListener('touchstart', function (e) { tx = e.touches[0].clientX; }, { passive: true });
    document.addEventListener('touchend', function (e) { if (tx == null) return; var dx = e.changedTouches[0].clientX - tx; if (Math.abs(dx) > 50) { dx < 0 ? D.next() : D.prev(); } tx = null; });
  }
  function toggleMenu(on) { var m = $('#menu'); on = on == null ? !m.classList.contains('on') : on; m.classList.toggle('on', on); }
  function full() { var d = document; if (!d.fullscreenElement) (d.documentElement.requestFullscreen || function () {}).call(d.documentElement); else d.exitFullscreen(); }

  /* ------------------------------------------------ boot */
  var started = false;
  function boot() {
    var bi = $('#boot-i'), bs = $('#boot-s');
    bi.style.width = '35%';
    var fontsReady = document.fonts && document.fonts.load ? Promise.all([document.fonts.load('700 20px PR'), document.fonts.load('500 20px PR'), document.fonts.load('400 20px PR')]) : Promise.resolve();
    // the map data is a separate 1.3 MB script: make sure it is really there (retry if a load failed)
    function mapReady(n) {
      return new Promise(function (res, rej) {
        if (window.MAPDATA && window.MAPDATA.meta) return res();
        if (n > 3) return rej(new Error('지도 데이터를 받지 못했습니다'));
        bs.textContent = '지도 데이터를 받는 중';
        var sc = document.createElement('script'); sc.src = 'world_map.js?r=' + n + '-' + Date.now();
        sc.onload = function () { mapReady(n + 1).then(res, rej); };
        sc.onerror = function () { setTimeout(function () { mapReady(n + 1).then(res, rej); }, 600 * n); };
        document.head.appendChild(sc);
      });
    }
    Promise.all([fontsReady.catch(function () {}), mapReady(1)]).catch(function (err) {
      bs.innerHTML = '3D를 불러오지 못했습니다 · <a href="" style="color:inherit;text-decoration:underline">새로고침</a>'; throw err;
    }).then(function () {
      bi.style.width = '60%'; bs.textContent = '서울 지도 · 건물 6,190동을 세우는 중';
      setTimeout(function () {
        var t0 = performance.now(); try { window.World.init($('#gl'), $('#labels')); D.initMs = Math.round(performance.now() - t0); } catch (err) { bs.innerHTML = '3D를 불러오지 못했습니다 · <a href="" style="color:inherit;text-decoration:underline">새로고침</a>'; throw err; }
        SC = window.SCENES; buildChrome();
        // decode every photo up front so the first visit to a photo scene does not stall on image decode
        var seen = {}; SC.forEach(function (sc) { var re = /img\/[\w.-]+\.(?:jpg|png|webp)/g, m; var hs = typeof sc.html === 'string' ? sc.html : ''; while ((m = re.exec(hs))) if (!seen[m[0]]) { seen[m[0]] = 1; var im = new Image(); im.src = m[0]; if (im.decode) im.decode().catch(function () {}); (D.keep = D.keep || []).push(im); } });
        bi.style.width = '100%'; bs.textContent = '준비 완료';
        var h = parseInt((location.hash || '').slice(1), 10), start = h >= 1 && h <= SC.length ? h - 1 : 0;
        show(start, { instant: true });
        if (D.shot) {
          $('#boot').style.display = 'none'; deck.classList.add('live'); started = true; document.body.classList.add('shot');
          // ?shot=1&fly=a,b,sec : frame of the flight from scene a to scene b, `sec` seconds in (QA of mid-transition frames)
          var fm = /[?&]fly=(\d+),(\d+),([\d.]+)/.exec(location.search);
          if (fm) { show(+fm[1] - 1, { instant: true }); setTimeout(function () { var tl = gsap.globalTimeline; show(+fm[2] - 1); var t0 = tl.time(); tl.pause(); tl.time(t0 + parseFloat(fm[3]), false); }, 400); }
          return;
        }
        setTimeout(function () {
          $('#boot').classList.add('out'); deck.classList.add('live'); started = true;
          // replay the opening animation for the first scene
          if (curEl) enter(curEl, .3);
        }, 350);
      }, 30);
    });
  }
  window.addEventListener('hashchange', function () { var h = parseInt(location.hash.slice(1), 10); if (started && h >= 1 && h - 1 !== D.i) show(h - 1); });
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot); else boot();
})();
/* scenes: the story, one continuous flight. Seoul → Gangnam → the block → the dig → the frame → the facade → the section
   → floors lifted apart → each floor → a capsule → a room → operation → money → the deal.
   w = world state (see World.DEF); t = [plan x, height, plan y]. */
(function () {
  'use strict';
  var sp = function (s) { return window.DECK.split(s); };
  var FY = [-7.5, -3.9, 0, 3.9, 6.9, 9.9, 12.9, 15.9, 18.9];   // B2 … 7F (drawing 2026. 11; storey heights assumed)
  var CLR = [60, 100, 800, 1010];          // keep world labels off the left panel

  /* ---------------- html helpers */
  function head(k, t, lead) { return '<p class="kicker" data-a>' + k + '</p><h2 class="title">' + sp(t) + '</h2>' + (lead ? '<p class="lead" data-a>' + lead + '</p>' : ''); }
  function stat(n, u, l, o) { o = o || ''; var num = /^[\d.,]+$/.test(n) ? ' data-n="' + n + '"' : ''; return '<div class="stat ' + o + '" data-a><div class="stat-n"' + num + '>' + n + (u ? '<small>' + u + '</small>' : '') + '</div><div class="stat-l">' + l + '</div></div>'; }
  function stats(a, cls) { return '<div class="stats ' + (cls || '') + '">' + a.join('') + '</div>'; }
  function kv(rows, cls) { return '<dl class="kv ' + (cls || '') + '">' + rows.map(function (r) { return '<div data-a><dt>' + r[0] + '</dt><dd>' + r[1] + '</dd></div>'; }).join('') + '</dl>'; }
  function bul(a) { return '<ul class="bul">' + a.map(function (x) { return '<li data-a>' + x + '</li>'; }).join('') + '</ul>'; }
  function src(s) { return '<p class="src" data-a>' + s + '</p>'; }
  function leg(a) { return '<div class="leg" data-a>' + a.map(function (x) { return '<span style="--c:' + x[1] + '">' + x[0] + '</span>'; }).join('') + '</div>'; }
  function panel(inner, cls) { return '<div class="veil"></div><div class="panel halo ' + (cls || '') + '">' + inner + '</div>'; }
  function sheet(k, t, lead, body, o) {
    o = o || {};
    return '<div class="sheet ' + (o.cls || '') + '"><div class="sh-head">' + head(k, t, lead) + '</div><div class="sh-body" style="' + (o.bs || '') + '">' + body + '</div>' + (o.src ? '<p class="foot-src" data-a>' + o.src + '</p>' : '') + '</div>';
  }
  function photo(img, cap, style) { return '<figure class="ph" data-a style="margin:0;' + (style || '') + '"><img src="img/' + img + '" alt="' + (cap || '') + '" loading="eager">' + (cap ? '<figcaption>' + cap + '</figcaption>' : '') + '</figure>'; }
  function hbars(rows, max, w) {
    return '<div class="hbars">' + rows.map(function (r) {
      return '<div class="hb ' + (r.c || '') + '" data-a><div class="hb-l">' + r.l + '</div><div class="hb-t"><div class="hb-x" style="width:' + (r.v / max * (w || 100)) + '%"></div><div class="hb-v" style="left:' + (r.v / max * (w || 100)) + '%">' + r.t + '</div></div></div>';
    }).join('') + '</div>';
  }
  function vbars(rows, max, h) {
    return '<div class="vbars" style="height:' + (h || 420) + 'px">' + rows.map(function (r) {
      return '<div class="vb ' + (r.c || '') + '"><div class="vb-v">' + r.t + '</div><div class="vb-x" style="height:' + (r.v / max * ((h || 420) - 110)) + 'px"></div><div class="vb-l">' + r.l + '</div></div>';
    }).join('') + '</div>';
  }
  function chap(no, t, items, dk) {
    return '<div class="veil wide' + (dk ? ' dk' : '') + '"></div><div class="chap"><div class="chap-n" data-a>' + no + '</div><h2 class="chap-t">' + sp(t) + '</h2><div class="chap-l">' + items.map(function (x, i) { return '<span data-a><i>' + x[0] + '</i>' + x[1] + '</span>'; }).join('') + '</div></div>';
  }
  function steps(a, now) {
    return '<div class="steps">' + a.map(function (s, i) {
      return '<div class="step ' + (i < now ? 'done' : i === now ? 'now' : '') + '" data-a><i class="dot"></i><div class="step-no">' + s[0] + '</div><div class="step-t">' + s[1] + '</div><div class="step-d">' + s[2] + '</div>' + (s[3] ? '<span class="step-g">' + s[3] + '</span>' : '') + '</div>';
    }).join('') + '</div>';
  }

  /* ---------------- world presets */
  function focus(i, o) {
    var base = i < 2, s = { focus: i, zt: 1, fcut: base ? 2.15 : 1.7, roof: 0, dig: 1, ctx: base ? .22 : 1, rlab: 0, t: [base ? 11.4 : 10.2, FY[i] + .4, base ? 6.9 : 4.8], r: base ? 64 : 54, el: base ? 58 : 55, az: -24, shx: .2, shy: .03, fov: 30 };
    for (var k = 0; k < 9; k++) s['f' + k] = (base ? k <= i : k === i) ? 1 : 0;
    for (var q in o || {}) s[q] = o[q];
    return s;
  }
  var BLD = function (o) { var s = { t: [10.5, 9, 6], r: 100, el: 20, az: -40, shx: -.2, spin: 2.2, dig: 1, dims: 0 }; for (var q in o || {}) s[q] = o[q]; return s; };
  var EXP = function (o) { var s = { explode: 1, ftag: 1, fcut: 2.2, roof: 0, dig: 1, t: [10.6, 25.5, 5.6], r: 140, el: 17, az: -34, shx: .16, ctx: .55, rlab: 0 }; for (var q in o || {}) s[q] = o[q]; return s; };
  var MAPG = { t: [-80, 0, 260], r: 2700, el: 58, az: 21, rise: .35, rail: 1, st: 1, rings: 1, pin: 1, water: 1 };
  // camera rule: walking forward, the view only ever closes in (map → district → building → floors → room); e2e.js asserts it
  var MAPS = { t: [-300, 0, 900], r: 7000, el: 60, az: 16, rise: .25, rail: .5, st: 1, pin: 1, water: 1, shx: .3, shy: -.02 };
  var ROOMV = function (o) { var s = { show: 1, rdim: 0, t: [9.5, 40 + .5, 2.0], r: 11, el: 50, az: 212, fov: 32, shx: .2, dig: 1, ctx: 1, sun: 1 }; for (var q in o || {}) s[q] = o[q]; return s; };

  /* ---------------- acts */
  window.ACTS = [
    { key: 'a0', no: '00', t: '개요' }, { key: 'a1', no: '01', t: '입지와 시장' }, { key: 'a2', no: '02', t: '대지와 건물' },
    { key: 'a3', no: '03', t: '운영' }, { key: 'a4', no: '04', t: '공간 구성' }, { key: 'a5', no: '05', t: '수익' }, { key: 'a6', no: '06', t: '협업 구조' }
  ];

  var S = window.SCENES = [];
  function add(o) { S.push(o); }

  function range(l, a, b, hot, note) {
    var M = 180, x0 = a / M * 100, x1 = b / M * 100;
    return '<div class="rg' + (hot ? ' hot' : '') + '" data-a><div class="rg-l">' + l + '</div><div class="rg-t"><i class="rg-x" data-w style="left:' + x0 + '%;width:' + Math.max(.9, x1 - x0) + '%"></i><span class="rg-v" style="left:' + x1 + '%">' + note + '</span></div></div>';
  }
  function bm(name, city, n, u, how, use, hot) {
    return '<div class="card' + (hot ? ' ink' : '') + '" data-a style="flex:1;display:flex;flex-direction:column;gap:14px"><div class="muted" style="font-size:17px;font-weight:700;letter-spacing:.08em">' + city + '</div><div style="font-size:27px;font-weight:700;line-height:1.2">' + name + '</div><div class="stat-n" style="font-size:56px">' + n + '<small>' + u + '</small></div><div style="font-size:18px;line-height:1.45"><span class="muted">' + (hot ? '구성' : '결합 방식') + '</span><br><b>' + how + '</b></div><div style="font-size:18px;line-height:1.45;margin-top:6px;padding-top:14px;border-top:1px solid var(--line)"><span class="muted">적용 요소</span><br><b>' + use + '</b></div></div>';
  }
  function acc(v) { return v === 1 ? '<i class="ok"></i>' : v === 0 ? '<i class="no"></i>' : '<b class="part">' + v + '</b>'; }
  function stack(name, a, b, c, tot, hot) {
    var M = 31.17, H = 470, k = H / M;
    return '<div class="stk' + (hot ? ' hot' : '') + '" data-a><div class="stk-v">' + tot + '</div><div class="stk-b" style="height:' + ((a + b + c) * k) + 'px"><i style="height:' + (c * k) + 'px;background:#c9c5bc"></i><i style="height:' + (b * k) + 'px;background:var(--bath)"></i><i style="height:' + (a * k) + 'px" class="m"></i></div><div class="stk-l">' + name + '</div></div>';
  }
  function wf(rows) {
    var M = 28.54, H = 440, k = H / M;
    return '<div class="wf">' + rows.map(function (r) {
      return '<div class="wf-c ' + (r.c || '') + '" data-a><div class="wf-t" style="height:' + (H + 40) + 'px"><i class="wf-x" style="bottom:' + (r.b * k) + 'px;height:' + (Math.abs(r.v) * k) + 'px"></i><span class="wf-v" style="bottom:' + ((r.b + Math.abs(r.v)) * k + 8) + 'px">' + r.t + '</span></div><div class="wf-l">' + r.l + '</div></div>';
    }).join('') + '</div>';
  }
  function party(en, ko, lines, hot) { return '<div class="card' + (hot ? ' ink' : '') + '" data-a style="flex:1"><div class="muted" style="font-size:17px;letter-spacing:.2em;font-weight:700">' + en + '</div><div style="font-size:40px;font-weight:700;margin:4px 0 18px">' + ko + '</div>' + bul(lines) + '</div>'; }
  function gantt(rows) {
    var M = 18;
    return '<div class="gt"><div class="gt-ax">' + [0, 3, 6, 9, 12, 15, 18].map(function (m) { return '<span style="left:' + (m / M * 100) + '%">M' + m + '</span>'; }).join('') + '</div>' + rows.map(function (r) {
      return '<div class="gt-r" data-a><div class="gt-l"><b>' + r[0] + '</b><small>' + r[3] + '</small></div><div class="gt-t">' + (r[1] === r[2] ? '<i class="gt-m ' + (r[4] || '') + '" style="left:' + (r[1] / M * 100) + '%"></i>' + (r[5] ? '<i class="gt-m ghost" style="left:' + (r[5] / M * 100) + '%"></i><em class="gt-gl" style="left:' + (r[5] / M * 100) + '%">지연 시 M' + r[5] + '</em>' : '') : '<i class="gt-x ' + (r[4] || '') + '" data-w style="left:' + (r[1] / M * 100) + '%;width:' + ((r[2] - r[1]) / M * 100) + '%"></i>') + '</div></div>';
    }).join('') + '</div>';
  }

  add({ id: 'cover', act: 'a0', menu: '표지', osm: true, clear: [40, 380, 1400, 1010],
    w: { t: [-450, 0, 900], r: 7600, el: 62, az: 21, rise: 0, rail: .38, st: 1, pin: 1, water: 1, shx: .3, shy: -.02 },
    html: '<div class="veil cover-v"></div><div class="cover"><div class="cover-k" data-a>VENDIT × FLAT ONE · 2026. 12</div><h1 class="cover-h"><span class="l1" data-a>역삼동 604-10 신축 운영 제안</span>' + sp('Hotel At Yeoksam') + '</h1><p class="cover-s" data-a>대욕장 · 캡슐 · 캐빈 · 객실 · 카페<small>운영 벤디트 · 설계 PM·인테리어 플렛원</small></p></div><div class="cover-by" data-a><span>서울 강남구 역삼동 604-10 · 논현로105길 42 · 호텔명은 가칭</span></div>' });

  add({ id: 'summary', act: 'a0', menu: '요약', clear: [0, 0, 1300, 1080],
    w: MAPS,
    html: sheet('00 — 요약', '운영은 벤디트, 설계 PM·인테리어는 플렛원<br>보수적으로 잡아도 소유주 연 8.35억 원', '근생 임대 시 예상 월세 6,000만 원을 그대로 보장하고 그 위 이익을 나눕니다. 도면 기준 130실, 캡슐 실당 매출을 직영 실적의 55%로 낮춘 보수적 기준에서 연 8.35억 원(보장 7.2억 + 배분 1.15억)입니다.',
      '<div class="colx" style="width:610px">' + stats([stat('28.54', '억 원', '연 매출 · 부가세 제외 · 보수적'), stat('11.05', '억 원', '연 영업이익 · 보수적 기준'), stat('6,000', '만 원', '소유주 월 보장액'), stat('8.35', '억 원', '소유주 연 수입', 'hot')], 'sm g2') +
      '<div style="margin-top:44px"><p class="h4" data-a>소유주 연 수입 · 억 원</p>' + hbars([{ l: '근생 임대', v: 7.2, t: '7.2', c: 'mute' }, { l: '제안 · 하방', v: 7.2, t: '7.20<small>보장</small>' }, { l: '제안 · 보수적 기준', v: 8.35, t: '8.35<small>+16%</small>', c: 'hot' }, { l: '제안 · 상향', v: 8.91, t: '8.91<small>+24%</small>' }], 8.91, 72) + '</div></div>' +
      '<div class="colx" style="width:540px">' + kv([['구성', '지하 2개 층 대욕장 · 1층 카페 겸 프런트 · 2~5층 캡슐 96 · 캐빈 24 · 6~7층 객실 10'], ['운영', '벤디트 · 셀프 체크인 · 성별 층 카드키 · 원격 관제'], ['설계·인테리어', '플렛원 · 설계 PM · 캡슐 모듈 · 가구'], ['인허가', '숙박(호스텔업) 가능 여부를 관할 구청과 먼저 확인 · 제3종일반주거 · 도면 용도 근린생활시설'], ['수익 구조', '월 보장액 우선 지급 + 초과 이익 30% 배분 · 운영 수수료 없음']], 'tight') + '</div>',
      { cls: 'narrow', bs: 'top:360px', src: '건축 도면(2026. 11) 기준 배치 · 보수적 가정(가동률 78% · 부대 매출 목표의 90% · 부가세 제외 · 매출의 5% 예비비 차감) · 모든 수치는 숙박업 인허가를 전제로 함 · 사업비는 설계 확정 후 산정(미정)' }) });

  add({ id: 'process', act: 'a0', menu: '진행 단계', map: false,
    w: MAPS,
    html: sheet('00 — 진행 단계', '계획 합의부터 오픈까지 약 15개월', '단계마다 담당과 결과물을 정합니다. 인허가 심의가 길어지면 최대 17개월까지 늘어날 수 있습니다.',
      '<div style="width:100%;padding-top:90px" class="big-steps">' + steps([
        ['01 · 지금', '도면 반영 기획', '건축 도면 반영 · 130실 배치 · 매출 모델<br><b>담당</b> 벤디트 · 플렛원<br><b>결과</b> 본 제안서'],
        ['02 · 1~3개월', '설계 반영', '숙박시설로 설계 변경 · 대욕장·객실 층 상세 · 인허가 협의<br><b>담당</b> 플렛원 · 벤디트<br><b>결과</b> 실시설계 반영안'],
        ['03 · 약 12개월', '공사', '신축 공사<br><b>담당</b> 소유주 · 시공사<br><b>결과</b> 준공<br><span class="muted">캡슐·캐빈 모듈 제작은 플렛원이 별도 병행</span>'],
        ['04 · 준공 즉시', '오픈 · 운영', '시스템 설치 · 판매 채널 사전 오픈 · 채용·교육<br><b>담당</b> 벤디트<br><b>결과</b> 첫 달부터 보장액']], 0) + '</div>',
      { cls: 'top', src: '건축 도면(2026. 11)의 계단 · 승강기 · 기계식 주차 위치는 그대로 두고, 칸막이와 실 배치를 새로 그렸습니다 · B1→B2 내부 계단 폐쇄, 6층 화장실은 린넨실로 전용 제안' }) });

  add({ id: 'ch1', act: 'a1', menu: '01 입지와 시장', osm: true, clear: [60, 200, 1100, 900],
    w: Object.assign({}, MAPG, { r: 6000, el: 60, rise: .35, shx: .2 }),
    html: chap('01', '입지와 시장', [['A', '입지 · 역세권'], ['B', '수요'], ['C', '주변 요금'], ['D', '사우나 + 캡슐 사례']]) });

  add({ id: 'locate', act: 'a1', menu: '입지 · 역세권', osm: true, clear: CLR,
    w: { t: [-60, 0, 330], r: 4900, el: 64, az: -25, rise: .8, rail: 1, st: 1, rings: 1, pin: 1, rlab: 1, shx: .2 },
    html: panel(head('01 — 입지', '직선 1km 안에<br>지하철역 5곳', '언주역(9호선)이 330m, 신논현역(9호선·신분당선) 550m, <span style="white-space:nowrap">역삼·강남역(2호선)</span> 760~880m, 학동역(7호선) 920m.') +
      stats([stat('330', 'm', '언주역 · 9호선', 'hot'), stat('550', 'm', '신논현역 · 9호선 · 신분당선'), stat('760', 'm', '역삼역 · 2호선')], 'col sm') +
      src('지도 위 거리는 대지 중심에서 역까지의 직선거리 · 원은 300m · 600m · 1km · 대지 위치는 지번 기준 추정 · 지도 © OpenStreetMap contributors')) });

  add({ id: 'demand', act: 'a1', menu: '수요', map: false,
    w: { t: [-120, 0, 160], r: 1350, el: 44, az: 40, rise: 1, rail: 1, st: 1, pin: 1, shx: .18 },
    html: sheet('01 — 수요', '2026년 방한 외국인은 10월까지<br>이미 2025년 연간을 넘음', null,
      '<div class="colx" style="width:520px">' + stats([stat('1,927', '만 명', '2026년 1~10월 방한 외국인<br>전년 같은 기간 +21.8%', 'hot'), stat('79', '%', '서울 호텔 가동률 2025'), stat('78.8', '%', '개별여행 비중 2025 4Q')], 'col sm') + '</div>' +
      '<div class="colx" style="flex:1"><p class="h4" data-a>방한 외국인 · 만 명</p>' + vbars([{ l: '2019', v: 1750, t: '1,750', c: 'mute' }, { l: '2020~22<br>생략', v: 0, t: '', c: 'brk' }, { l: '2023', v: 1103, t: '1,103', c: 'mute' }, { l: '2024', v: 1637, t: '1,637', c: 'mute' }, { l: '2025', v: 1894, t: '1,894' }, { l: '2026 · 1~10월', v: 1927, t: '1,927', c: 'hot' }], 1927, 520) + '</div>',
      { cls: 'full', src: '자료: 한국관광공사 · 문화체육관광부 · 쿠시먼앤드웨이크필드 · 2026. 12 조회 · 2026년은 1~10월 누계' }) });

  add({ id: 'pricing', act: 'a1', menu: '주변 요금', map: false,
    w: { t: [-120, 0, 160], r: 1350, el: 44, az: 40, rise: 1, rail: 1, st: 1, pin: 1, shx: .18 },
    html: sheet('01 — 주변 요금', '캡슐 65,000원은 호텔 앳 강남 실제 요금대(6~16.5만 원)의 하단', '캐빈 90,000원은 인근 캐빈(5.6~8.1만 원)보다 높습니다. 창 · 2.1m 천장 · 잠금문이 있는 1.9 × 2.5m 1인실 기준이며, 캐빈을 63,000원으로 낮춰도 소유주 연 7.93억 원입니다. 객실 130,000원은 욕실이 있는 9.4㎡ 기준입니다.',
      '<div class="colx" style="flex:1.45"><p class="h4" data-a>숙박 · 1박 1인 · 천 원</p><div class="rgs"><div class="rg-ax">' + [0, 20, 40, 60, 80, 100, 120, 140, 160, 180].map(function (v) { return '<span style="left:' + (v / 180 * 100) + '%">' + v + '</span>'; }).join('') + '</div>' +
      range('호텔 앳 강남 · 남성 캡슐', 60, 110, 0, '60~110') + range('호텔 앳 강남 · 여성 캡슐', 65, 165, 0, '65~165') + range('몽헤브 캐빈즈 강남 · 캐빈', 56, 59, 0, '56~59') + range('고유인&캐빈즈 선릉 · 여성', 80, 82, 0, '평균 81') +
      range('본 건 · 캡슐', 64, 66, 1, '65') + range('본 건 · 캐빈', 89, 91, 1, '90') + range('본 건 · 객실', 129, 131, 1, '130') + '</div></div>' +
      '<div class="colx" style="flex:1"><div class="card" data-a><p class="h4">사우나 · 1회</p>' + hbars([{ l: '서울 대중목욕탕 평균', v: 11, t: '11,000', c: 'mute' }, { l: '스파레이 서초', v: 16, t: '16,000', c: 'mute' }, { l: '클럽케이 선릉', v: 19, t: '17,000~19,000', c: 'mute' }, { l: '<b>본 건</b>', v: 15, t: '15,000', c: 'hot' }], 19, 52) + '</div></div>',
      { cls: 'full', src: '범위는 주중~주말 또는 성별 요금 · 자료: 코리아차트(2026. 10) · 호텔스닷컴 · 트립닷컴 · 비짓강남(2026. 12. 10 조회) · 소비자24(2026. 7)' }) });

  add({ id: 'benchmark', act: 'a1', menu: '사우나 + 캡슐 사례', map: false,
    w: { t: [-120, 0, 160], r: 1350, el: 44, az: 40, rise: 1, rail: 1, st: 1, pin: 1, shx: .18 },
    html: sheet('01 — 사우나 결합 숙박 사례', '도쿄 · 나고야는 숙박에 사우나를 결합<br>서울에서는 벤디트가 신논현에서 캡슐 호텔 직영', null,
      '<div style="display:flex;gap:22px;width:100%;flex-direction:column"><div style="display:flex;gap:22px">' +
      bm('도시(℃) 에비스', '도쿄', '162', '캡슐', '남 102 · 여 60 캡슐 · 사우나 단독 이용 가능', '성별 층 분리 · 외부 이용권') +
      bm('사우나&캡슐 홋쿠오(北欧)', '도쿄 우에노', '198', '실', '사우나 · 노천탕 · 남성 전용 · 나이트 플랜', '심야 이용 상품') +
      bm('BASE LAYER HOTEL', '나고야', '186', '실', '12㎡ 객실 · 투숙객 전용 사우나 예약제', '상층 객실 모듈 · 1층 F&B') +
      bm('호텔 앳 강남', '서울 신논현', '36', '실', '2단 캡슐 · 라운지 · 셀프 키친 · 현장 2명', '캡슐 규격 · 카페 겸 프런트', 1) + '</div>' +
      '<div class="card hot" data-a style="padding:20px 30px;font-size:24px;font-weight:700"><span style="opacity:.8;font-size:17px;letter-spacing:.14em;margin-right:18px">본 건</span>지하 두 개 층 대욕장 + 하늘로 열린 선큰 + 성별 캡슐 층 + 객실 · 외부 대욕장 이용 매출까지 한 건물에서</div></div>',
      { cls: 'full', bs: 'top:310px;align-items:center', src: '자료: Time Out Tokyo · 잘란 · 유통뉴스 · 라쿠텐 트래블 · 벤디트 결산 · 2026. 12 조회' }) });

  add({ id: 'ch2', act: 'a2', menu: '02 대지와 건물', osm: true, clear: [60, 200, 1100, 900],
    w: { t: [11.6, 0, 7.1], r: 900, el: 52, az: 8, rise: 1, skin: 0, pin: 1, rlab: 1, shx: .2 },
    html: chap('02', '대지와 건물', [['A', '대지와 규모'], ['B', '매스'], ['C', '층별 면적'], ['D', '층별 구성'], ['E', '출입 권한']]) });

  add({ id: 'site', act: 'a2', menu: '대지와 규모', osm: true, clear: CLR,
    w: { t: [11.6, 0, 7.1], r: 430, el: 46, az: 4, rise: 1, skin: 0, parcel: 1, pfill: 1, pin: 1, rlab: 1, shx: .2, seq: { parcel: [.9, 1.4] } },
    html: panel(head('02 — 대지와 규모', '두 도로가 만나는 모퉁이 대지 120평<br>지하 2층 · 지상 7층') +
      kv([['주소', '역삼동 604-10 · 논현로105길 42'], ['접도', '남측 8m 도로 25.3m · 서측 6m 도로 15.7m'], ['용도지역', '제3종일반주거'], ['대지', '396.3㎡ · 120평'], ['규모', '지하 2층 · 지상 7층 · 철근콘크리트'], ['연면적', '1,711.42㎡ · 약 518평'], ['건폐율 · 용적률', '49.90% · 288.32% (법정 50% · 300%)'], ['주차', '13대 · 지하 기계식 + 지상 2'], ['최고 높이', '22.95m']], 'tight') +
      src('건축 도면(2026. 11) · 지도상 대지 위치는 지번 기준 추정 · 주변 건물 높이 일부 추정')) });

  add({ id: 'mass', act: 'a2', menu: '매스 · 골조', clear: CLR,
    w: { t: [10.8, 4, 6.2], r: 150, el: 24, az: -38, rise: 1, dig: 1, frame: 1, skin: 0, dims: 1, hdims: 1, parcel: 1, shx: .2, ctx: .9, seq: { dig: [0, 1.1], frame: [.9, 2.6, 'power2.out'] } },
    html: panel(head('02 — 매스', '지하 2개 층을 파고<br>지상 7개 층을 올림', '건축 면적 197.75㎡(약 60평). 6층은 2~5층보다 북측으로 3.0m, 7층은 4.1m 물러난 계단형 단면입니다.') +
      stats([stat('22.95', 'm', '최고 높이'), stat('9', '개 층', '지하 2 · 지상 7'), stat('197.75', '㎡', '건축 면적')], 'col sm') +
      src('건축 도면(2026. 11) 치수 · 골조 간격과 층고는 가정')) });

  add({ id: 'areas', act: 'a2', menu: '층별 면적', clear: [0, 0, 1920, 1080],
    w: EXP({ shx: -.3, shy: .1, ftag: 0, spin: 1.2, ctx: .5 }),
    html: sheet('02 — 층별 면적', '연면적 1,711㎡(약 518평)에 130실', null,
      '<div class="colx" style="flex:1"><table class="t tight9" data-a><thead><tr><th>층</th><th>제안 용도</th><th class="r">도면 면적</th><th class="r">실 수</th></tr></thead><tbody>' +
      [['7F', '객실', '100.92㎡', '객실 5', 'var(--room)'], ['6F', '객실 · 린넨 · 투숙객 테라스', '129.10㎡', '객실 5', 'var(--room)'], ['5F', '남성 캡슐 · 캐빈', '176.60㎡', '캡슐 24 · 캐빈 6', 'var(--men)'], ['4F', '남성 캡슐 · 캐빈', '176.60㎡', '캡슐 24 · 캐빈 6', 'var(--men)'], ['3F', '여성 캡슐 · 캐빈 · 발코니', '197.75㎡', '캡슐 24 · 캐빈 6', 'var(--women)'], ['2F', '여성 캡슐 · 캐빈 · 발코니', '197.75㎡', '캡슐 24 · 캐빈 6', 'var(--women)'], ['1F', '카페 겸 프런트 · 차량 진입', '163.88㎡', '—', '#16181d'], ['B1', '여성 대욕장 · 기계식 주차', '298.52㎡', '—', 'var(--women)'], ['B2', '남성 대욕장 · 기계실 · 주차', '270.30㎡', '—', 'var(--men)']]
        .map(function (r) { return '<tr><td><span class="sw" style="--c:' + r[4] + '"></span><b>' + r[0] + '</b></td><td>' + r[1] + '</td><td class="r">' + r[2] + '</td><td class="r">' + r[3] + '</td></tr>'; }).join('') +
      '<tr class="tot"><td>합계</td><td>지상 1,142.60㎡ · 지하 568.82㎡</td><td class="r">1,711.42㎡</td><td class="r">130</td></tr></tbody></table>' +
      '<p class="src" data-a style="margin-top:14px">도면 층별 면적(전용 + 공용 + 주차) · 옥탑 27.05㎡ 제외 · 건폐율 49.90% · 용적률 288.32% (법정 50% · 300%)</p></div>',
      { cls: 'right' }) });

  add({ id: 'program', act: 'a2', menu: '층별 구성', clear: CLR,
    w: EXP({ seq: { explode: [.2, 2.2, 'power2.inOut'] } }),
    html: panel(head('02 — 층별 구성', '성별로 층과 욕장을 나눈<br>130실 구성', '여성은 2·3층과 B1 대욕장, 남성은 4·5층과 B2 대욕장으로 동선이 이어지고, 6·7층은 객실입니다.') +
      stats([stat('96', '캡슐', '여성 48 · 남성 48'), stat('24', '캐빈', '여성 12 · 남성 12'), stat('10', '객실', '6 · 7층')], 'sm') +
      leg([['여성 구역', 'var(--women-a)'], ['남성 구역', 'var(--men-a)'], ['객실', 'var(--room-a)'], ['카페 · 공용', '#d8d1c4']]) +
      src('층을 들어 올린 모습 · 계단 · 승강기는 도면 위치 그대로, 칸막이는 제안 · 각 층 바닥에서 약 2m 높이로 자른 평면')) });

  add({ id: 'access', act: 'a2', menu: '출입 권한', clear: CLR,
    w: EXP({ dev: 1 }),
    html: panel(head('02 — 출입 권한', '카드키 하나로 층 · 욕장 · 승강기를<br>성별로 제어') +
      '<table class="t acc" data-a><thead><tr><th>층</th><th class="c">여성<br>투숙객</th><th class="c">남성<br>투숙객</th><th class="c">6·7층<br>객실</th><th class="c">대욕장<br>외부</th><th class="c">카페<br>손님</th></tr></thead><tbody>' +
      [['6·7F 객실', 0, 0, 1, 0, 0], ['4·5F 남성', 0, 1, 0, 0, 0], ['2·3F 여성', 1, 0, 0, 0, 0], ['1F 카페·프런트', 1, 1, 1, 1, 1], ['B1 여성 대욕장', 1, 0, '여성만', '여성만', 0], ['B2 남성 대욕장', 0, 1, '남성만', '남성만', 0]]
        .map(function (r) { return '<tr><td><b>' + r[0] + '</b></td>' + r.slice(1).map(function (v) { return '<td class="c">' + acc(v) + '</td>'; }).join('') + '</tr>'; }).join('') + '</tbody></table>' +
      kv([['승강기', '카드키에 따라 누를 수 있는 층이 정해짐'], ['외부 이용', '1층 키오스크 이용권 · 해당 욕장 층만'], ['계단', '층 출입문 카드키 · 피난 방향은 상시 개방 · 선큰 계단은 2차 피난']], 'tight') + leg([['카드키 리더 · 도어락 · 게이트', '#c9452c']]), 'wide') });

  add({ id: 'ch4', act: 'a3', menu: '03 운영', clear: [60, 200, 1100, 900],
    w: EXP({ ftag: 0, dev: 1, shx: .2 }),
    html: chap('03', '운영', [['A', '벤디트'], ['B', '호텔 앳 강남'], ['C', '더 아르코 호텔'], ['D', '플렛원'], ['E', '운영 시스템'], ['F', '게스트 여정'], ['G', '운영 인력']]) });

  add({ id: 'vendit', act: 'a3', menu: '벤디트', map: false,
    w: EXP({ ftag: 0, dev: 1, shx: .2 }),
    html: sheet('03 — 벤디트', '시스템 도입 1,464곳<br>직영 호텔 4곳 운영', null,
      '<div class="colx" style="width:560px">' + stats([stat('1,464', '곳', '시스템 도입 사업장 · 약 4만 6,000실'), stat('1', '조 원', '누적 예약 거래대금'), stat('182', '실', '직영 호텔 4곳'), stat('2021년', '', '설립 · 본사 31명')], 'col sm') + '</div>' +
      '<div class="colx" style="width:420px"><p class="h4" data-a>매출 · 억 원</p>' + vbars([{ l: '2023', v: 19, t: '19', c: 'mute' }, { l: '2025', v: 49, t: '49' }, { l: '2026 추정', v: 100, t: '100', c: 'hot' }], 100, 480) + '</div>' +
      '<div class="colx" style="flex:1">' + photo('gangnam_ext.jpg', '호텔 앳 강남 · 직영', 'height:520px') + '</div>',
      { cls: 'full', src: '자료: 벤디트 · 2026. 11 · 2023 · 2025년 감사 수치(2024년 생략), 2026년 추정(11월 실적 + 12월 전망)' }) });

  add({ id: 'gangnam', act: 'a3', menu: '호텔 앳 강남', map: false,
    w: EXP({ ftag: 0, dev: 1, shx: .2 }),
    html: sheet('03 — 호텔 앳 강남', '36실 캡슐 호텔을 현장 2명으로 운영', null,
      '<div class="colx" style="flex:1.15">' + photo('gangnam_capsule.jpg', '2단 캡슐 · 서울 신논현', 'height:560px') + '</div>' +
      '<div class="colx" style="width:430px">' + stats([stat('36', '실', '캡슐 · 2026. 3 개관'), stat('2', '명', '현장 인력', 'hot'), stat('9,000', '만 원', '월 숙박 매출 (약) · 부가세 제외'), stat('9.6', '', '평점 · 10점 만점')], 'col sm') + '</div>' +
      '<div class="colx" style="width:430px;gap:16px">' + photo('gangnam_cafe.jpg', '카페 카운터 겸 프런트', 'height:250px') + '<div class="card" data-a><p class="h4">본 건 적용</p>' + kv([['캡슐 규격', '1.2 × 1.1 × 2.2m · 2단'], ['프런트', '카페 카운터 겸임'], ['체크인', '키오스크 · 전자 등록카드']], 'tight') + '</div></div>',
      { cls: 'full', src: '벤디트 직영 · 플렛원 설계·시공 · 자료: 벤디트 결산(2026) · 여기어때(2026. 8)' }) });

  add({ id: 'arco', act: 'a3', menu: '더 아르코 호텔', map: false,
    w: EXP({ ftag: 0, dev: 1, shx: .2 }),
    html: sheet('03 — 더 아르코 호텔', '인수 후 성수기 월매출<br>0.6~0.8억 → 3.0억 원', null,
      '<div class="colx" style="flex:1">' + photo('arco.jpg', '대구 수성구 · 49실', 'height:560px') + '</div>' +
      '<div class="colx" style="width:420px"><p class="h4" data-a>성수기 월매출 · 억 원</p>' + vbars([{ l: '인수 전', v: .8, t: '0.6~0.8', c: 'mute' }, { l: '벤디트 인수 후', v: 3.0, t: '3.0', c: 'hot' }], 3, 470) + '<div class="chip hot" data-a style="align-self:center;margin-top:16px;font-size:24px;font-weight:700">약 ×4</div></div>' +
      '<div class="colx" style="width:460px">' + stats([stat('2.7', '억 원', '직원 1명당 연 매출<br>50실 미만 평균의 약 1.9배', 'hot')], 'sm') + kv([['채널', 'OTA · 직접 예약'], ['요금', '평일 · 주말 · 시즌'], ['상품', '컨셉룸 · 대실 · 레스토랑']], 'tight') + '</div>',
      { cls: 'full', src: '자료: 벤디트 결산 · 한국호텔업협회 · 통계청(2024)' }) });

  add({ id: 'flatone', act: 'a3', menu: '플렛원', map: false,
    w: EXP({ ftag: 0, dev: 1, shx: .2 }),
    html: sheet('03 — 플렛원', '호텔 앳 강남을 설계부터 모듈 제작까지 직접 완성', null,
      '<div style="display:grid;grid-template-columns:1.3fr 1fr;grid-template-rows:1fr 1fr;gap:18px;flex:1.4">' + photo('gangnam_capsule.jpg', '호텔 앳 강남 · 캡슐 모듈 제작 · 시공', 'grid-row:span 2') + photo('gangnam_cafe.jpg', '호텔 앳 강남 · 카페 카운터 겸 프런트') + photo('fo_office.jpg', '플렛원 작업 사례 · 오피스 · 커튼 파티션') + '</div>' +
      '<div class="colx" style="width:470px">' + kv([['실적', '호텔 앳 강남 설계·시공 · 캡슐 모듈 · 가구·FF&E'], ['본 건', '설계 PM · 대욕장·객실 층 인테리어 · 캡슐·캐빈 제작'], ['방식', '호텔 앳 강남과 같은 캡슐 규격 · 운영 동선 기준 설계 PM']]) + '</div>',
      { cls: 'full' }) });

  add({ id: 'system', act: 'a3', menu: '운영 시스템', clear: CLR,
    w: EXP({ dev: 1, ftag: 0, az: -24, el: 12, fcut: 2.0 }),
    html: panel(head('03 — 운영 시스템', '예약부터 체크아웃까지 셀프<br>야간은 원격 관제') +
      kv([['예약 · 객실 · 매출', 'VPMS'], ['셀프 체크인', 'VKIOSK · 1분'], ['층별 출입', 'Keytech 도어락 · 카드키로 성별 층 · 욕장 층만'], ['대욕장 외부 이용', '키오스크 이용권 · 라커 키 발급'], ['판매', 'VCMS · 유형별 요금 · 약 20개 채널 동시'], ['야간', '통합 관제 · 현장 당직 1명 · 원격']], 'tight') +
      '<div style="display:flex;gap:14px;margin-top:22px">' + photo('kiosk4.jpg', '4세대 키오스크', 'height:250px;flex:1.1') + photo('control.jpg', '통합 관제', 'height:250px;flex:1') + '</div>', 'wide') });

  add({ id: 'journey', act: 'a3', menu: '게스트 여정', clear: [0, 640, 1920, 1080],
    w: focus(2, { path: 1, az: -38, el: 34, r: 75, t: [7.6, .8, 4.6], shx: 0, shy: .12, zt: 0, dev: 1, seq: { path: [.4, 3.6, 'none'] } }),
    html: '<div class="veil bot"></div><div class="panel halo" style="top:120px;width:1300px">' + head('03 — 게스트 여정', '도착 전 등록 · 키오스크 1분 체크인') + '</div>' +
      '<div style="position:absolute;left:84px;right:84px;bottom:108px">' + steps([['01', '예약', '자동 수집 · 배정'], ['02', '도착 전', '신분 · 서명 사전 등록'], ['03', '체크인', 'QR · 키오스크 약 1분'], ['04', '입장', '게이트 · 층 카드키 · 성별 층'], ['05', '대욕장', '같은 키로 욕장 · 라커'], ['06', '체크아웃', '자동 정산 · 청소 배정']], 2) + '</div>' });

  add({ id: 'staffing', act: 'a3', menu: '운영 인력', map: false,
    w: focus(2, { path: 1, az: -38, el: 34, r: 75, t: [7.6, .8, 4.6], shx: 0, shy: .12, zt: 0, dev: 1 }),
    html: sheet('03 — 운영 인력', '현장 6명이 130실을 운영', null,
      '<div class="colx" style="width:600px">' + stats([stat('6', '명', '현장 직원 · 교대 포함', 'hot'), stat('168', '시간', '주당 프런트 상시 운영')], 'sm') +
      '<table class="t" data-a style="margin-top:36px"><thead><tr><th>역할</th><th class="r">인원</th><th>비고</th></tr></thead><tbody><tr><td style="white-space:nowrap"><b>카페 · 프런트</b></td><td class="r"><b>4</b></td><td>상시 1명 · 야간 교대</td></tr><tr><td><b>객실 · 대욕장</b></td><td class="r"><b>2</b></td><td>대욕장 관리 겸임 · 정비·린넨 외주</td></tr></tbody></table></div>' +
      '<div class="colx" style="flex:1"><p class="h4" data-a>현장 1명당 실 수 · 직영 호텔 중 3곳</p>' + hbars([{ l: '<b>호텔 앳 강남</b>36실 2명', v: 18, t: '18' }, { l: '<b>송담 호텔</b>49실 3명', v: 16, t: '16', c: 'mute' }, { l: '<b>더 아르코</b>49실 8명', v: 6, t: '6', c: 'mute' }, { l: '<b>본 건</b>130실 6명', v: 21.7, t: '22', c: 'hot' }], 21.7, 78) + '</div>',
      { bs: 'align-items:flex-start;top:330px', cls: 'full', src: '호텔 앳 강남 · 카페 카운터 겸 프런트 운영 방식 적용 · 카페·프런트 4명 × 주 42시간 = 프런트 상시 1명(주 168시간) · 카페 피크 2명째는 객실 인력 지원 · 야간은 원격 관제 병행 · 객실 정비·린넨과 대욕장 청소·점검은 성별 외주 인력으로 운영비에 반영' }) });

  add({ id: 'ch3', act: 'a4', menu: '04 공간 구성', clear: [60, 200, 1100, 900],
    w: { t: [10.2, 9.5, 5.2], r: 75, el: 18, az: -30, dig: 1, skin: 1, shx: .2, sun: 1 },
    html: chap('04', '공간 구성', [['A', '외관 · 단면'], ['B', 'B1 · B2 대욕장 · 선큰'], ['C', '1층 카페 · 프런트'], ['D', '2~5층 캡슐 · 캐빈'], ['E', '6 · 7층 객실'], ['F', '디자인']]) });

  add({ id: 'facade', act: 'a4', menu: '외관 방향', dark: true, cls: 'dk', clear: CLR,
    w: { t: [8.4, 10.2, 2.2], r: 65, el: 7, az: -36, fov: 34, rise: 1, dig: 1, skin: 1, night: .85, glow: .35, shx: .22, shy: .02, ctx: 1, seq: { skin: [0, 2.6, 'power2.out'], night: [.8, 2.2] } },
    html: '<div class="veil dk"></div><div class="panel halo">' + head('04 — 외관 방향', '화강석과 금속 프레임<br>깊은 창이 층마다 반복', '도면의 마감(화강석 · 금속패널)을 따라, 캐빈과 객실마다 금속 프레임의 깊은 창 하나를 둡니다. 두 도로가 만나는 모퉁이에 버건디 세로 사인을 세웁니다.') +
      bul(['1층 카페가 8m 도로 쪽으로 열려 외부 손님을 받음', '투숙객 입구는 6m 도로 쪽 · 차량은 동측 필로티로 카리프트까지', '6 · 7층은 도면대로 북측으로 물러난 계단형 단면']) +
      src('외관 스터디 · 도면 마감 기준 · 패널 분할과 색은 설계 단계에서 확정') + '</div>' });

  add({ id: 'section', act: 'a4', menu: '단면', clear: CLR,
    w: { t: [12.5, 7.6, 5.4], r: 72, el: 5, az: 90, fov: 30, rise: 1, dig: 1, skin: 1, xsec: 1, xc: 12.5, sdims: 1, shx: .2, ctx: 1, seq: { xsec: [.5, 1.6] } },
    html: panel(head('04 — 단면', '지하 두 개 층은 대욕장<br>6·7층은 북측 계단식 후퇴') +
      kv([['최고 높이', '22.95m · 지상 7층 (도면)'], ['층고 (가정)', '1층 3.9m · 2~7층 3.0m'], ['6층', '북측 3.0m 후퇴 · 5층 지붕은 투숙객 테라스'], ['7층', '북측 4.1m 후퇴 · 6층 지붕은 녹화'], ['선큰', 'B2 바닥에서 하늘까지 열린 빛 우물 · 공용 피난 계단'], ['주차', '13대 · 카리프트 + 지하 순환식 + 지상 2']], 'tight') +
      src('개념 단면 · 대지 · 건물 치수는 도면, 층고는 가정 · 절단 위치는 선큰을 지나는 남북 방향')) });

  add({ id: 'b1', act: 'a4', menu: 'B1 여성 대욕장', clear: CLR,
    w: focus(1),
    html: panel(head('04 — 여성 대욕장 · B1', '탈의 · 파우더에서 바로<br>샤워 20석과 탕 세 개로', '여성 카드키로만 입장 · 기계식 주차는 방화벽 너머로 분리 · 선큰 쪽은 반투명 유리로 빛만 들임') +
      stats([stat('180.8', '㎡', '전용 면적 (도면)'), stat('20', '석', '좌식 샤워', 'hot')], 'sm') +
      kv([['탕', '온탕 · 열탕 · 냉탕 · 건식 사우나'], ['탈의 · 파우더', '라커 약 60 · 파우더 6석 · 화장실 3칸'], ['피난', '코어 계단 + 선큰 계단 · 2방향']], 'tight') +
      src('도면 기준 배치 제안 · 방수 · 배수 · 탕 하중은 설계 단계 확정')) });

  add({ id: 'sunk', act: 'a4', menu: '선큰 단면', clear: CLR,
    w: { t: [12.5, -2.6, 8.4], r: 60, el: 9, az: 90, fov: 30, rise: 1, dig: 1, skin: 1, xsec: 1, xc: 12.5, b1s: 1, f3: 0, f4: 0, f5: 0, f6: 0, f7: 0, f8: 0, roof: 0, shx: .2, ctx: 1, sun: 1, seq: { xsec: [.4, 1.4] } },
    html: panel(head('04 — 선큰', '지하 2층까지 하늘로 열린 빛 우물<br>두 욕장의 채광과 2차 피난로', '도면의 선큰(약 10평)으로 B1 · B2 두 욕장에 하늘빛과 바람이 닿습니다. 사람이 머무는 공간이 아니라 빛 우물이고, 계단은 두 층 공용 2차 피난로입니다.') +
      stats([stat('2', '개 층', 'B2 바닥에서 하늘까지'), stat('10', '평', '선큰 면적 (도면)', 'hot')], 'sm') +
      bul(['욕장 쪽은 아래 벽 · 위 반투명 유리 · 피난 전용 방화문 1곳(평상시 닫힘 · 경보 연동)', '선큰 계단은 B1 · B2 공용 피난 전용 · 상시 개방 · 경보 연동', '지상 쪽 유리 난간 · 대나무 식재로 시선 차단']) +
      src('개념 단면 · 선큰을 지나는 가상 절단 · 피난 · 차폐 방식은 설계 단계 확정')) });

  add({ id: 'b2', act: 'a4', menu: 'B2 남성 대욕장 · 선큰', clear: CLR,
    w: focus(0, { r: 60 }),
    html: panel(head('04 — 남성 대욕장 · 기계실 · B2', '선큰 빛을 받는 남성 대욕장<br>여과 · 보일러실은 같은 층에', '남성 카드키로만 입장 · B1 욕장 물도 같은 기계실에서 여과 · 소화수조와 화장실은 도면 위치 그대로') +
      stats([stat('136.2', '㎡', '도면 전용 · 기계실 · 수조 포함'), stat('11', '석', '좌식 샤워 · 4·5층 샤워 부스 별도')], 'sm') +
      kv([['탕', '온탕 · 냉탕 · 건식 사우나'], ['탈의', '라커 약 40'], ['선큰', '채광 · 환기 · 공용 피난 계단']], 'tight') +
      src('도면 기준 배치 제안 · 기계식 주차는 방화벽으로 분리')) });

  add({ id: 'f1', act: 'a4', menu: '1층 카페 · 프런트', clear: CLR,
    w: focus(2, { path: 1, r: 56, seq: { path: [.8, 3.2, 'power1.inOut'] } }),
    html: panel(head('04 — 프런트 · 카페 라운지 · 1F', '카페가 프런트를 겸하고<br>외부 손님도 이용') +
      stats([stat('30', '석', '카페 · 라운지 (약)'), stat('2', '대', '셀프 체크인 키오스크')], 'sm') +
      bul(['투숙객은 6m 도로 입구 → 키오스크 → 게이트 → 승강기', '카페는 8m 도로 쪽 통창 · 카페 직원이 프런트 겸임', '서측 라운지에 셀프 키친 · 투숙객 교류 공간', '차량은 동측 필로티 → 카리프트 → B1 · B2 주차']) +
      src('도면 1층 33평(일반음식점) 기준 · 붉은 선은 투숙객 동선')) });

  add({ id: 'f2', act: 'a4', menu: '2·3층 여성 캡슐 · 캐빈', clear: CLR,
    w: focus(3, { r: 54 }),
    html: panel(head('04 — 여성 캡슐 · 캐빈 · 2·3F', '2·3층 같은 배치<br>층당 30실 · 외부 발코니') +
      stats([stat('24', '캡슐', '3열 × 4칸 × 2단'), stat('6', '캐빈', '남측 · 창 하나씩'), stat('60', '실', '2·3층 합계', 'hot')], 'sm') +
      bul(['층 출입은 여성 카드키만', '캐빈 1.9 × 2.5m · 잠금문 · 수납', '파우더 · 라운지 · 발코니 · 화장실 2 · 샤워는 B1']) +
      src('도면 2~5층 평면(19.6 × 9.4m) 기준 배치 제안')) });

  add({ id: 'f4', act: 'a4', menu: '4·5층 남성 캡슐 · 캐빈', clear: CLR,
    w: focus(5, { r: 54 }),
    html: panel(head('04 — 남성 캡슐 · 캐빈 · 4·5F', '4·5층 같은 배치<br>남성 전용 60실') +
      stats([stat('24', '캡슐', '2단 · 층당'), stat('6', '캐빈', '남측 · 층당'), stat('176.6', '㎡', '층 면적 (도면)')], 'sm') +
      bul(['층 출입은 남성 카드키만', '층마다 샤워 부스 4 · 세면 · 라커 · 라운지', '대욕장은 B2 · 아침 샤워 승강기 대기 분산']) +
      src('도면 면적표상 4·5층이 2·3층보다 21.15㎡ 작아 발코니 제외로 해석 · 설계 확인')) });

  add({ id: 'f5', act: 'a4', menu: '6·7층 객실', clear: CLR,
    w: focus(7, { r: 52 }),
    html: panel(head('04 — 객실 · 6·7F', '남향 객실 10실<br>6층은 테라스 라운지') +
      stats([stat('10', '실', '6층 5 · 7층 5'), stat('9.4', '㎡', '객실', 'hot'), stat('57', '㎡', '6층 테라스 (약)')], 'sm') +
      bul(['벤디트 · 플렛원 기준 모듈 2.4 × 3.9m', '창가 가로 침대 · 욕실 · 시스템 수납 벽', '5층 지붕을 투숙객 테라스로 · 대욕장은 성별에 따라 B1 · B2']) +
      src('도면 6층 19.6 × 6.4m · 7층 19.6 × 5.3m 기준 배치 제안 · 도면 6층 화장실 2곳은 린넨실로 전용')) });

  add({ id: 'units', act: 'a4', menu: '캡슐 · 캐빈', clear: CLR,
    w: { show: 1, cdim: 1, t: [4.4, 40 + 1.0, 1.0], r: 21, el: 24, az: -24, fov: 32, shx: .22, dig: 1, ctx: 1, sun: 1 },
    html: panel(head('04 — 캡슐 · 캐빈', '캡슐은 호텔 앳 강남 규격<br>캐빈은 서서 생활할 수 있는 1인실') +
      '<div style="display:flex;gap:18px;margin-top:30px">' +
      '<div class="card" data-a style="flex:1"><p class="h4">캡슐 · 96</p><div class="stat-n" style="font-size:44px">65,000<small>원</small></div><p class="muted" style="font-size:18px;margin:8px 0 0">1.2 × 1.1 × 2.2m · 블라인드 · 조명 · 콘센트</p></div>' +
      '<div class="card" data-a style="flex:1"><p class="h4">캐빈 · 24</p><div class="stat-n" style="font-size:44px">90,000<small>원</small></div><p class="muted" style="font-size:18px;margin:8px 0 0">1.9 × 2.5 × 2.1m · 잠금문 · 수납 · 창</p></div></div>' +
      photo('gangnam_capsule.jpg', '호텔 앳 강남 캡슐 · 같은 규격', 'height:250px;margin-top:18px')) });

  add({ id: 'room', act: 'a4', menu: '기준 객실', clear: CLR,
    w: { show: 1, rdim: 1, t: [9.4, 40 + .5, 1.95], r: 12, el: 56, az: 205, fov: 32, shx: .2, dig: 1, ctx: 1, sun: 1 },
    html: panel(head('04 — 기준 객실 · 6·7F', '9.4㎡에 1.5m 침대 · 욕실 · 수납') +
      stats([stat('9.4', '㎡', '2.4 × 3.9m', 'hot'), stat('130,000', '원', '기준가')], 'sm') +
      kv([['침대', '1.5 × 2.0m · 창가 가로'], ['욕실', '변기 · 샤워'], ['수납 벽', '깊이 0.36m · 시스템장형 · 라이트형'], ['색', '딥그린 헤드보드 · 올리브 · 웜 우드']], 'tight') +
      photo('c_room.jpg', '객실 컨셉 · 플렛원', 'height:210px;margin-top:22px')) });

  add({ id: 'design', act: 'a4', menu: '디자인 방향', map: false,
    w: { show: 1, rdim: 1, t: [9.4, 40 + .5, 1.95], r: 12, el: 56, az: 205, fov: 32, shx: .2, dig: 1, ctx: 1, sun: 1 },
    html: sheet('04 — 디자인 방향', '1층 · 복도 · 객실을 한 가지 재료 팔레트로', null,
      '<div style="display:grid;grid-template-columns:1.25fr 1fr 1fr;grid-template-rows:1fr 1fr;gap:18px;flex:1">' +
      photo('c_lobby.jpg', '1F 프런트 · 카페', 'grid-row:span 2') + photo('c_lounge.jpg', '1F 라운지') + photo('c_corridor.jpg', '객실 층 복도') + photo('c_room.jpg', '6·7F 객실', 'grid-column:span 2') + '</div>' +
      '<div class="colx" style="width:300px;gap:12px"><p class="h4" data-a>재료 팔레트</p>' +
      [['화강석', '#d4d0c8'], ['스테인리스', '#a7abaf'], ['석고', '#ece8e0'], ['버건디', '#6e2430'], ['올리브', '#7a8442'], ['웜 우드', '#b88b5e'], ['딥그린', '#2f4a3c'], ['어두운 금속', '#3a3936']].map(function (c) { return '<div class="swt" data-a><i style="background:' + c[1] + '"></i>' + c[0] + '</div>'; }).join('') + '</div>',
      { cls: 'full', bs: 'top:300px', src: '이미지: 플렛원 컨셉 이미지 · 본 건 적용안은 설계 단계에서 확정' }) });

  add({ id: 'ch5', act: 'a5', menu: '05 수익', clear: [60, 200, 1100, 900],
    w: ROOMV(),
    html: chap('05', '수익', [['A', '판매 구성과 요금'], ['B', '연 매출'], ['C', '손익과 배분'], ['D', '소유주 연 수입'], ['E', '가동률 · 요금별']]) +
      '<div class="card ink" data-a style="position:absolute;right:96px;bottom:130px;width:500px"><p class="h4">소유주 연 수입 · 보수적 기준</p><div class="stat-n" style="font-size:92px;color:#ff8a6c" data-n="8.35">8.35<small>억 원</small></div><div style="display:flex;gap:30px;margin-top:16px;font-size:19px"><span><span class="muted">월 보장 × 12</span><br><b style="font-size:26px">7.2억</b></span><span><span class="muted">초과 이익 30%</span><br><b style="font-size:26px">1.15억</b></span><span><span class="muted">근생 임대 대비</span><br><b style="font-size:26px">+16%</b></span></div></div>' });

  add({ id: 'inventory', act: 'a5', menu: '판매 구성과 요금', map: false, w: ROOMV(),
    html: sheet('05 — 판매 구성과 요금 · 보수적 기준', '캡슐 1실 일 매출 4.6만 원 · 호텔 앳 강남 실적의 55%', null,
      '<table class="t" data-a style="flex:1"><thead><tr><th>구분</th><th class="r">수량</th><th class="r">기준가</th><th class="r">가동률</th><th class="r">연 매출 · 백만 원</th><th style="width:330px"></th></tr></thead><tbody>' +
      [['캡슐 · 여성 48 · 남성 48', '96', '65,000원', '78%', 1615], ['캐빈 · 여성 12 · 남성 12', '24', '90,000원', '78%', 559], ['객실 · 6 · 7층', '10', '130,000원', '78%', 336]].map(function (r) { return '<tr><td><b>' + r[0] + '</b></td><td class="r">' + r[1] + '</td><td class="r">' + r[2] + '</td><td class="r">' + r[3] + '</td><td class="r"><b>' + r[4].toLocaleString() + '</b></td><td><i class="ibar" data-w style="width:' + (r[4] / 1615 * 100) + '%"></i></td></tr>'; }).join('') +
      '<tr class="hi"><td><b>숙박 합계</b></td><td class="r"><b>130</b></td><td></td><td></td><td class="r"><b>2,511</b></td><td class="muted">88.0%</td></tr>' +
      '<tr><td><b>대욕장 외부 이용</b></td><td class="r">일 36명</td><td class="r">15,000원</td><td></td><td class="r"><b>179</b></td><td><i class="ibar b" data-w style="width:' + (179 / 1615 * 100) + '%"></i><span class="muted" style="margin-left:12px">6.3%</span></td></tr>' +
      '<tr><td><b>카페</b></td><td></td><td class="r">일 49.5만 원</td><td></td><td class="r"><b>164</b></td><td><i class="ibar b" data-w style="width:' + (164 / 1615 * 100) + '%"></i><span class="muted" style="margin-left:12px">5.7%</span></td></tr>' +
      '<tr class="tot"><td>합계</td><td></td><td></td><td></td><td class="r" style="font-size:30px;color:var(--brick)">2,854</td><td></td></tr></tbody></table>',
      { cls: 'full', src: '보수적 가정 · 가동률 78%는 서울 호텔 평균(79%) 수준 · 대욕장·카페는 목표(일 40명 · 55만 원)의 90% · 요금은 부가세 포함 소비자가 · 매출은 부가세 제외 · 4.6만 = 65,000원 × 78% ÷ 1.1 · 8.3만 = 호텔 앳 강남 숙박 매출 월 약 9,000만 원(부가세 제외) ÷ 36실 ÷ 30일 · 백만 원 · 합계는 반올림 전 값' }) });

  add({ id: 'revenue', act: 'a5', menu: '연 매출', map: false, w: ROOMV(),
    html: sheet('05 — 연 매출', '보수적 기준 연 매출 28.54억 원<br>영업이익 11.05억 원', null,
      '<div class="colx" style="width:560px"><div class="stks">' + stack('하방', 20.28, 1.59, 1.46, '23.3억') + stack('보수적 기준', 25.11, 1.79, 1.64, '28.5억', 1) + stack('상향', 27.36, 1.99, 1.82, '31.2억') + '</div>' + leg([['숙박', 'var(--ink)'], ['대욕장 외부 이용', 'var(--bath)'], ['카페', '#c9c5bc']]) + '</div>' +
      '<div class="colx" style="flex:1;padding-top:40px"><table class="t" data-a><thead><tr><th>안</th><th class="r">가동률</th><th class="r">요금</th><th class="r">대욕장 · 카페</th><th class="r">월평균 매출</th><th class="r">연 영업이익</th></tr></thead><tbody>' +
      '<tr><td><b>하방</b></td><td class="r">70%</td><td class="r">기준가 −10%</td><td class="r">목표 −20%</td><td class="r">약 1.94억</td><td class="r">7.06억</td></tr>' +
      '<tr class="hi"><td><b>보수적 기준</b></td><td class="r">78%</td><td class="r">기준가</td><td class="r">목표 −10%</td><td class="r"><b>약 2.38억</b></td><td class="r"><b>11.05억</b></td></tr>' +
      '<tr><td><b>상향</b></td><td class="r">85%</td><td class="r">기준가</td><td class="r">목표</td><td class="r">약 2.60억</td><td class="r">12.89억</td></tr></tbody></table>' +
      '<div class="card" data-a style="margin-top:28px;padding:22px 28px"><p class="h4" style="color:var(--brick)">보수적으로 잡은 이유</p><p style="font-size:20px;line-height:1.6;margin:6px 0 0">신축 · 신규 브랜드라 첫해 실적이 없습니다. 캡슐 실당 매출은 호텔 앳 강남 실적의 55%로 낮추고 부가세를 뺐습니다. 가동률은 서울 호텔 평균(79%) 수준인 78%, 부대 매출은 목표의 90%로 잡고 매출의 5%를 예비비로 따로 뺐습니다. 오픈 첫해 가동률이 오르는 기간에도 월 보장액은 그대로 지급됩니다. 제안서의 모든 수입 수치는 이 기준입니다.</p></div></div>',
      { cls: 'full', src: '연간 · 영업이익은 예비비(매출의 5%) 차감 후 · 영업이익이 보장액에 못 미치는 해에는 차액을 벤디트가 채움' }) });

  add({ id: 'pnl', act: 'a5', menu: '손익과 배분', map: false, w: ROOMV(),
    html: sheet('05 — 손익과 배분 · 보수적 기준', '영업이익 11.05억 원 중 소유주 몫 8.35억 원', null,
      '<div class="colx" style="flex:1"><p class="h4" data-a>연간 · 억 원</p>' + wf([
        { l: '매출<br>부가세 제외', v: 28.54, b: 0, t: '28.54' }, { l: '인건비<br>6명', v: 2.45, b: 26.09, t: '−2.45', c: 'neg' }, { l: '정비·린넨', v: 3.77, b: 22.32, t: '−3.77', c: 'neg' }, { l: '수도광열', v: 3.40, b: 18.92, t: '−3.40', c: 'neg' }, { l: '판매 수수료<br>10%', v: 2.85, b: 16.07, t: '−2.85', c: 'neg' }, { l: '기타 고정비<br>수선 포함', v: 3.10, b: 12.97, t: '−3.10', c: 'neg' }, { l: '카페 원가<br>30%', v: .49, b: 12.48, t: '−0.49', c: 'neg' }, { l: '예비비<br>5%', v: 1.43, b: 11.05, t: '−1.43', c: 'neg' },
        { l: '영업이익', v: 11.05, b: 0, t: '11.05', c: 'sub' }, { l: '① 월 보장<br>× 12', v: 7.2, b: 0, t: '7.20', c: 'hot' }, { l: '초과 이익', v: 3.85, b: 7.2, t: '3.85', c: 'mute' }, { l: '② 소유주<br>30%', v: 1.15, b: 7.2, t: '1.15', c: 'hot' }, { l: '운영 70%', v: 2.70, b: 8.35, t: '2.70*', c: 'mute' }]) + '</div>' +
      '<div class="colx" style="width:400px;gap:20px;padding-top:40px">' + stats([stat('38.7', '%', '영업이익률 · 예비비 차감 후'), stat('8.35', '억', '소유주 연 수입 ① + ②', 'hot'), stat('76', '%', '영업이익 중 소유주 몫')], 'col sm') + '</div>',
      { cls: 'full', src: '보수적 기준(가동률 78% · 기준가 · 부대 매출 목표의 90%) · 운영비는 직영 실적 기준 가정 + 예비비 5% · 매출은 부가세 제외 · 판매 수수료 = OTA · 결제 · 기타 고정비 = 보험 · 소모품 · 시스템 · 대욕장 설비 수선(0.3억) · 부가세·감가상각·재산세 제외 · 카페 원가 = 카페 매출의 30% · 사업비는 설계 확정 후 산정(미정) · *합계 맞춤 반올림' }) });

  add({ id: 'owner', act: 'a5', menu: '소유주 연 수입', map: false, w: ROOMV(),
    html: sheet('05 — 소유주 연 수입', '최저 7.2억은 근생 임대와 같고<br>보수적 기준 +16% · 상향 +24%', null,
      '<div class="colx" style="flex:1.3;padding-top:20px">' + hbars([{ l: '<b>근생 임대</b>소유주 측 예상 월세 6,000만 원', v: 7.2, t: '7.2억', c: 'mute' }, { l: '<b>제안 · 하방</b>70% · 기준가 −10% · 부대 −20%', v: 7.2, t: '7.20억<small>보장</small>' }, { l: '<b>제안 · 보수적 기준</b>가동률 78%', v: 8.35, t: '8.35억<small>+16%</small>', c: 'hot' }, { l: '<b>제안 · 상향</b>85% · 부대 100%', v: 8.91, t: '8.91억<small>+24%</small>' }], 8.91, 74) + '</div>' +
      '<div class="colx" style="width:520px">' + kv([['공실', '근생은 층마다 공실 위험 · 제안은 보장액 고정'], ['지하 2개 층', '근생 임차인 찾기 어려움 · 대욕장으로 매출'], ['상층 6 · 7층', '작은 근생 층도 객실로 매출'], ['운영 지표', 'PMS 대시보드로 매일 확인']]) + '</div>',
      { cls: 'full', src: '연간 · 근생 임대는 보증금 운용 수익 제외' }) });

  add({ id: 'sens', act: 'a5', menu: '가동률 · 요금별 소유주 수입', map: false, w: ROOMV(),
    html: sheet('05 — 가동률 · 요금별 소유주 수입', '가동률 약 61%면 영업이익으로 보장액 충당<br>그 아래로 내려가도 7.2억 원은 그대로', null,
      '<div class="colx" style="flex:1.3"><table class="t sens" data-a><thead><tr><th>가동률 / 요금</th><th class="c">기준가 −10%</th><th class="c">기준가</th><th class="c">기준가 +10%</th></tr></thead><tbody>' + '<tr class="be"><td><b>손익분기 · 약 61%</b></td><td class="c">7.20 <small>보장</small></td><td class="c" style="background:rgba(22,24,29,.06)">7.20 <small>영업이익 = 보장액</small></td><td class="c">7.70</td></tr>' +
      [['60%', 7.20, 7.20, 7.63], ['65%', 7.20, 7.48, 8.01], ['70%', 7.24, 7.81, 8.39], ['78% · 보수적 기준', 7.71, 8.35, 8.99], ['85%', 8.13, 8.83, 9.52]].map(function (r, ri) {
        return '<tr><td><b>' + r[0] + '</b></td>' + r.slice(1).map(function (v, j) { var a = (v - 7.2) / (9.52 - 7.2); return '<td class="c' + (ri === 3 && j === 1 ? ' me' : '') + '" style="background:rgba(201,69,44,' + (.06 + a * .32).toFixed(2) + ')">' + v.toFixed(2) + (v === 7.2 ? ' <small>보장</small>' : '') + '</td>'; }).join('') + '</tr>';
      }).join('') + '</tbody></table></div>' +
      '<div class="colx" style="width:470px;gap:18px">' + '<div class="card" data-a><p class="h4">표 안 최저 조합</p><div class="stat-n" style="font-size:56px">7.20<small>억</small></div><p class="muted" style="font-size:18px;margin:8px 0 0">가동률 약 69% 미만 · 기준가 −10% · 영업이익이 보장액에 못 미쳐도 7.2억 지급</p></div>' +
      '<div class="card ink" data-a><p class="h4">보장액</p><div class="stat-n" style="font-size:56px">7.2<small>억</small></div><p class="muted" style="font-size:18px;margin:8px 0 0">성과와 관계없이 매년 지급 · 하방안(가동률 70% · 기준가 −10% · 부대 매출 목표 −20%)도 7.2억</p></div></div>',
      { cls: 'full', src: '연간 · 억 원 · 대욕장·카페 매출은 보수적 기준(목표의 90%)으로 고정 · 예비비(매출의 5%) 차감 · 매출 부가세 제외 · 카페 원가 30% 반영 · 보장액 충당 가동률 약 61%는 기준가 기준 · 기준가 −10%면 약 69%' }) });

  add({ id: 'ch6', act: 'a6', menu: '06 협업 구조', clear: [60, 200, 1100, 900],
    w: ROOMV({ r: 10.4, az: 218 }),
    html: chap('06', '협업 구조', [['A', '공동 운영 구조'], ['B', '조건 가안'], ['C', '설계 반영 항목'], ['D', '일정'], ['E', '다음 단계']]) });

  add({ id: 'structure', act: 'a6', menu: '공동 운영 구조', map: false, w: ROOMV({ r: 10.4, az: 218 }),
    html: sheet('06 — 공동 운영 구조', '소유주는 건물 · 벤디트는 운영 · 플렛원은 공간', null,
      '<div class="colx" style="width:100%;gap:22px"><div style="display:flex;gap:26px;align-items:stretch">' +
      party('OWNER', '소유주', ['건물 신축 · 준공', '운영 지표 열람', '월 보장 6,000만 + 초과 이익 30%']) +
      '<div class="arr" data-a><span>위탁 운영</span><i></i></div>' +
      party('VENDIT', '벤디트', ['초기 운영 기획 · 상품·요금', '오픈 준비 · 인허가 운영 서류', '운영 · 판매 채널 · 시스템', '월 보장액 지급 · 월간 리포트'], 1) +
      '<div class="arr" data-a><span>설계 PM · 인테리어</span><i></i></div>' +
      party('FLAT ONE', '플렛원', ['설계 PM · 운영 요구사항 반영 검토', '대욕장 · 객실 층 인테리어 설계', '캡슐 · 캐빈 모듈 · 가구 제작', '준공 후 유지보수']) + '</div>' +
      '<div class="card" data-a style="display:flex;gap:30px;align-items:center;padding:22px 30px"><b style="font-size:18px;letter-spacing:.14em;color:var(--brick);white-space:nowrap">소유주에게 공유</b><span style="font-size:22px;font-weight:500">실시간 PMS 대시보드 계정 · 월간 매출·가동률·ADR 리포트 · 분기 운영 협의회</span></div></div>',
      { bs: 'align-items:center;bottom:200px', cls: 'full' }) });

  add({ id: 'terms', act: 'a6', menu: '조건 가안', map: false, w: ROOMV({ r: 10.4, az: 218 }),
    html: sheet('06 — 조건 가안', '보장액은 오픈 첫 달부터 · 남은 이익은 30 : 70', null,
      '<div class="colx" style="flex:1.2">' + kv([['운영 방식', '위탁운영 · 최소 보장(MG) + 성과 배분'], ['월 보장액', '6,000만 원 · 부가세 별도 · 오픈 첫 달부터'], ['초과 이익 배분', '소유주 30 : 운영 70'], ['배분 기준', '보장액 지급 후 영업이익'], ['전제', '숙박업 인허가 확정 · 불가 시 본 조건 효력 없음 · 대욕장 단독 운영 등 대안은 별도 협의'], ['운영 수수료', '없음 · 보장액 미달 위험은 벤디트 부담'], ['정산', '보장액 매월 · 배분 분기'], ['기간', '10년 · 갱신 협의']], 'tight') +
      '<p class="src" data-a style="font-size:18px;margin-top:20px"><b style="color:var(--ink)">함께 정할 항목</b> · 이행 담보 방식(보증보험 · 보증금) · 보장액 조정 주기 · 계약 종료 시 인수인계 절차 · 보장액 부족분 보전의 이월 여부 · 배분 대상 비용 범위 · 장기수선 주기</p></div>' +
      '<div class="colx" style="width:520px"><p class="h4" data-a>월 매출 2.38억의 배분 순서 · 보수적 기준</p><div class="flow">' +
      [['운영비 · 예비비 포함', 1.46, '', '#c9c5bc'], ['① 월 보장', .60, '매월 우선 지급', 'var(--brick)'], ['② 소유주 30%', .10, '분기 정산', '#e07a62'], ['운영 70%', .22, '', 'var(--ink)']].map(function (r) { return '<div class="fl" data-a><i style="background:' + r[3] + ';height:' + (r[1] / 2.38 * 430) + 'px"></i><span><b>' + r[1].toFixed(2) + '</b> ' + r[0] + (r[2] ? '<small>' + r[2] + '</small>' : '') + '</span></div>'; }).join('') +
      '</div><p class="src" data-a>아래부터 차례로 지급 · 억 원</p></div>',
      { cls: 'full', src: '수치는 조건 협의 후 확정' }) });

  add({ id: 'dstage', act: 'a6', menu: '설계 반영 항목', map: false, w: ROOMV({ r: 10.4, az: 218 }),
    html: sheet('06 — 설계 반영 항목', '준공 후 바꾸기 어려운 항목을 설계에 미리 반영', null,
      '<table class="t" data-a style="font-size:20px"><thead><tr><th>#</th><th>항목</th><th>설계에 반영할 내용</th><th>이유</th></tr></thead><tbody>' +
      [['01', '용도 · 인허가', '일반주거지역 관광숙박시설 기준 · 지구단위계획 허용 용도 · 호스텔업 등록기준(공용 취사장 · 교류 공간) · 목욕장업 · 주차', '가장 먼저 · 가부 확인'], ['02', '대욕장', '지하 방수 · 배수 구배 · 탕 하중 · B2 기계실은 코어에서 직접 출입', '준공 후 변경 어려움'], ['03', '객실 · 캡슐 층 · 1층', '6·7층 욕실 10곳 수직 배관 샤프트 · 4·5층 샤워 부스 · 1층 손님 화장실 신설 · 환기', '배관·덕트 위치'], ['04', '승강기 · 출입', '층별 카드키 · 승강기 1대 인승 · 속도 상향 검토 · 도면 B1→B2 내부 계단 폐쇄', '성별 층 분리'], ['05', '전기 · 가스 · 오수', '사우나·급탕 전력 · 가스 용량 · 캡슐 전원 회로 · 정화조 130인조(도면) 재산정', '수전 · 오수 용량'], ['06', '피난 · 소방', '코어 계단 + 선큰 계단 2방향 · 숙박 소방 기준', '지하 욕장 피난'], ['07', '선큰 · 테라스', '선큰 배수 · 시선 차단 · 공용 피난 · 6층 테라스 방수 · 출입', '두 욕장 채광 · 테라스 운영']]
        .map(function (r) { return '<tr><td class="muted">' + r[0] + '</td><td><b>' + r[1] + '</b></td><td>' + r[2] + '</td><td class="muted">' + r[3] + '</td></tr>'; }).join('') + '</tbody></table>',
      { cls: 'full', bs: 'top:300px', src: '설계 단계에서 함께 반영하면 오픈 전 재공사를 줄일 수 있습니다 · 인허가 요건은 관할 구청 협의로 확정' }) });

  add({ id: 'schedule', act: 'a6', menu: '일정', map: false, w: ROOMV({ r: 10.4, az: 218 }),
    html: sheet('06 — 일정', '계획 합의 후 약 15개월에 오픈 · 심의 지연 시 최대 17개월', null,
      '<div style="width:100%">' + gantt([['기본 계획 합의', 0, 0, '본 제안서 · 공동', 'hot'], ['설계 · 인허가', 0, 3, '숙박 가부 확인 먼저 · 플렛원 · 벤디트'], ['인허가 지연 시', 3, 5, '착공 · 오픈 최대 2개월 이동', 'hatch'], ['신축 공사', 3, 15, '약 12개월 · 소유주 · 시공사', 'dk'], ['모듈 · 가구 제작', 10, 14, '플렛원'], ['오픈 준비', 12, 15, '벤디트'], ['준공 · 오픈', 15, 15, 'M15 오픈', 'hot', 17], ['안정화', 15, 18, '벤디트']]) + '</div>',
      { cls: 'full', src: 'M = 계획 합의 후 개월 · 일정은 숙박 인허가 가부 확인 후 확정 · 착공 시점은 설계·인허가 일정에 따라 결정' }) });

  add({ id: 'next', act: 'a6', menu: '다음 단계 · 연락처', dark: true, cls: 'dk', clear: [0, 0, 1920, 1080],
    w: ROOMV({ r: 9.8, az: 226, el: 46, night: 1, glow: .6, shx: .3, shy: -.04 }),
    html: '<div class="veil dk"></div><div class="panel halo" style="width:920px">' + head('06 — 다음 단계', '도면 반영안을 함께 검토하고<br>숙박 인허가 가능 여부부터 확인') +
      '<div class="nx">' + [['01 · 즉시', '반영안 검토', '130실 배치 · 층별 구성 · 매출', '배치 확정'], ['02 · 1~2주', '숙박 가능 여부 확인', '관광숙박시설 기준 · 목욕장 · 주차', '구청 사전 협의 결과(가부)'], ['03 · 협의 후', '조건 협의', '보장액 · 배분 · 기간', '운영 계약안'], ['04 · 합의 즉시', '설계 반영', '플렛원 설계 PM 합류', '설계 변경 일정표']].map(function (s) { return '<div data-a><small>' + s[0] + '</small><b>' + s[1] + '</b><span>' + s[2] + '</span><em>→ ' + s[3] + '</em></div>'; }).join('') + '</div>' +
      '<div class="nx-sum" data-a><span>제안 요지</span><b>월 6,000만 원 보장 + 초과 이익 30%</b><b class="big">연 8.35억 원<small style="display:block;font-size:17px;font-weight:500;opacity:.7;margin-top:6px">보수적 기준 · 상향 시 8.91억</small></b></div></div>' +
      '<div class="contact" data-a><div><small>VENDIT</small><span class="big">천명아 팀장</span></div><div><small>MAIL</small><span>tino@vendit.co.kr</span></div><div><small>PHONE</small><span>010-6803-5442</span></div><div><small>PARTNER</small><span>플렛원 · FLAT ONE</span></div></div>' });
})();
