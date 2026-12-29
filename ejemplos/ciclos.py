# Cuenta uno a uno los ciclos de cuatro que pasan por cada arista y los compara con (28) y (29).
# Usa 24 grafos regulares al azar de 6 a 18 puntos. Las igualdades no piden que se eviten los dos libros.
# Counts the four-cycles through each edge one by one and compares them with (28) and (29) on 24 random regular graphs.
# Uso / usage: python3 ciclos.py
import itertools, random
random.seed(2912)
def regular(N, k):
    # parte de un grafo circulante de grado k y lo mezcla con intercambios de dos aristas, que conservan los grados
    E = {frozenset((x, (x + i) % N)) for x in range(N) for i in range(1, k // 2 + 1)}
    if k % 2: E |= {frozenset((x, x + N // 2)) for x in range(N // 2)}
    L = [tuple(sorted(e)) for e in E]
    for _ in range(40 * len(L)):
        i, j = random.sample(range(len(L)), 2); (p, q), (r, s) = L[i], random.sample(L[j], 2)
        if len({p, q, r, s}) == 4 and frozenset((p, r)) not in E and frozenset((q, s)) not in E:
            E -= {frozenset(L[i]), frozenset(L[j])}; E |= {frozenset((p, r)), frozenset((q, s))}; L[i], L[j] = (p, r), (q, s)
    assert all(sum(x in e for e in E) == k for x in range(N)); return E
aristas = fallas = grafos = 0
for N, d in ((6, 1), (10, 1), (10, 3), (14, 1), (14, 3), (18, 3)):
    a = (N // 2 - d) // 2; b = a + d; V = range(N); assert 2 * (a + b) == N
    for _ in range(4):
        E = regular(N, (N - 1 - d) // 2); grafos += 1
        S = [[0 if x == y else (1 if frozenset((x, y)) in E else -1) for y in V] for x in V]
        assert all(sum(f) + d == 0 for f in S)                                             # diagonal ajustada nula
        u = [[0 if x == z else (a if S[x][z] == 1 else b) - 1 - sum(S[x][y] == S[x][z] == S[z][y] for y in V if y != x and y != z) for z in V] for x in V]
        ley28 = all(4 * sum(u[y][z] for y in V) == N - 1 - d * d for z in V)
        for x, z in itertools.combinations(V, 2):
            pares = impares = cubo = 0
            for y in V:
                for w in V:
                    cubo += S[x][y] * S[y][w] * S[w][z]
                    if y != x and y != z and w != x and w != z and y != w:
                        if S[x][y] * S[y][w] * S[w][z] * S[z][x] == 1: pares += 1
                        else: impares += 1
            A = sum(u[y][z] for y in V if y != x and S[x][y] == S[x][z]); B = sum(u[y][z] for y in V if y != x and S[x][y] == -S[x][z])
            aristas += 1; fallas += not (ley28 and impares - pares == d * d - 1 + 4 * u[x][z] + 8 * A and S[x][z] * cubo == d * d + 4 * u[x][z] + 8 * B)
print('grafos / graphs', grafos, '· aristas / edges', aristas, '· fallas / mismatches', fallas)
