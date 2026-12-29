# Cocientes del teorema 7: grados ajustados (tope 6), norma (tope 14) y cortes (tope 7).
# Muestra 1: las coloraciones al azar de la tabla 2 (misma semilla y mismo orden de sorteo que comprueba_grande.py).
# Muestra 2: los 65 testigos publicos de [20]. En las dos se agregan los cortes de un punto contra sus vecinos de un color.
# Quotients of Theorem 7 for the random sample of Table 2 and for the 65 public witnesses, with one-point cuts added.
# Uso / usage: python3 cocientes.py witnesses     (necesita numpy / needs numpy)
import glob, os, sys, numpy as np
rng = np.random.default_rng(2912)
def paginas(S):
    R = (S == 1).astype(np.int64); Z = (S == -1).astype(np.int64); r = (R @ R)[R == 1]; z = (Z @ Z)[Z == 1]
    return int(r.max() if r.size else 0) + 1, int(z.max() if z.size else 0) + 1
def simetrica(P):
    N = len(P); S = np.triu(np.where(rng.random((N, N)) < P, 1, -1), 1); return (S + S.T).astype(np.int64)
def un_punto(S, M): return max(int((S == 1).sum(1).max()), int((S == -1).sum(1).max())) / M      # |Y|^2/(M*1*|Y|)
def muestra_al_azar():
    con = 0; p = [0.0] * 4
    for _ in range(900):
        N = int(rng.integers(3, 90)); tipo = rng.integers(4); h = rng.random() * .45
        if tipo == 0: P = np.full((N, N), .5 + h * rng.choice([-1, 1]))
        elif tipo == 1: g = rng.random(N) < rng.random(); P = np.where(g[:, None] == g[None, :], .5 + h, .5 - h)
        elif tipo == 2: g = rng.random(N) < rng.random(); P = np.where(g[:, None] & g[None, :], .5 + h, .5 - h)
        else: u = rng.random(N); P = np.clip((u[:, None] + u[None, :]) / 2 + (rng.random() - .5) * .6, 0, 1)
        S = simetrica(P); a, b = paginas(S); a += int(rng.integers(0, 3)); b += int(rng.integers(0, 3))
        d = b - a; s = max(0, 2 * (a + b) - N); M = (s + 1) * N; de = S.sum(1) + d; T = S + np.diag(de); Q = T @ T
        if not (s <= N and d * d <= M): continue
        con += 1; q = [(de ** 2).max() / M, np.linalg.eigvalsh(Q.astype(float))[-1] / M, 0.0, un_punto(S, M)]
        for _ in range(30):
            m = rng.random(N); c1, c2 = sorted(rng.random(2)); X = m < c1; Y = (m >= c1) & (m < c2 + .3)
            if X.any() and Y.any(): q[2] = max(q[2], int(S[np.ix_(X, Y)].sum()) ** 2 / (M * X.sum() * Y.sum()))
        p = [max(i, j) for i, j in zip(p, q)]
    return con, p
def testigos(carpeta):
    p = [0.0] * 3; r = []
    for f in sorted(glob.glob(os.path.join(carpeta, 'a*_b*.txt'))):
        v = {l.split()[0]: list(map(int, l.split()[1:])) for l in open(f) if l.strip()}
        a, b, m = v['a'][0], v['b'][0], v['m'][0]; N = 2 * m
        A = np.zeros(m, int); A[v['A']] = 1; B = np.zeros(m, int); B[v['B']] = 1; i = np.arange(m); D = (i[None] - i[:, None]) % m
        R = np.block([[A[D], B[D]], [B[D].T, 1 - A[D]]]); np.fill_diagonal(R, 0); assert (R == R.T).all()
        S = 2 * R - 1; np.fill_diagonal(S, 0); T = S + np.diag(S.sum(1) + b - a); Q = T @ T
        assert N == 2 * (a + b) and (Q - np.diag(np.diag(Q))).max() <= 0                                       # teorema 1, s = 0
        n2 = np.linalg.eigvalsh(T.astype(float)); n2 = max(-n2[0], n2[-1]) ** 2; r.append((n2 / N) ** .5)
        p = [max(i, j) for i, j in zip(p, [(np.diag(T) ** 2).max() / N, n2 / N, un_punto(S, N)])]
    return len(r), p, min(r), max(r)
n, p = muestra_al_azar()
print(f'al azar / random: {n} coloraciones · grados {p[0]:.3f} · norma {p[1]:.3f} · cortes sorteados {p[2]:.3f} · cortes de un punto {p[3]:.3f}')
n, p, lo, hi = testigos(sys.argv[1])
print(f'testigos / witnesses: {n} · grados {p[0]:.3f} · norma {p[1]:.3f} · cortes de un punto {p[2]:.3f} · valor propio mayor / sqrt(N) de {lo:.3f} a {hi:.3f}')
