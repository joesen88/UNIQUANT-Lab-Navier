import math

def dot3(u, v):
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2]

def momentum_weight(w0, M_ref, e):
    n = len(M_ref)
    return [[w0 if j == i else max(0.0, dot3(M_ref[i], e[i][j])) for j in range(n)] for i in range(n)]

def force_transition_prob(w):
    P = []
    for row in w:
        z = sum(row)
        P.append([val / z for val in row])
    return P

def prob_redirect(P, R, M):
    n = len(M)
    out = [[0.0, 0.0, 0.0] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            p = P[i][j]
            if p != 0.0:
                for d in range(3):
                    out[i][d] += p * sum(R[i][j][d][c] * M[j][c] for c in range(3))
    return out

def neumann_partial_sum(P, R, alpha, N, F_ext):
    n = len(F_ext)
    S = [row[:] for row in F_ext]
    K_pow = [row[:] for row in F_ext]
    for k in range(1, N + 1):
        K_pow = prob_redirect(P, R, K_pow)
        coeff = (1.0 - alpha) ** k
        for i in range(n):
            for d in range(3):
                S[i][d] += coeff * K_pow[i][d]
    return S

if __name__ == "__main__":
    stations = ["Cuxhaven", "Brunsbuettel", "Glueckstadt", "Schulau", "St. Pauli", "Bunthaus"]
    n = len(stations)
    e = [[[1.0 if j == i + 1 else (-1.0 if j == i - 1 else 0.0), 0.0, 0.0] for j in range(n)] for i in range(n)]
    M_ref = [[1.2, 0.0, 0.0], [1.1, 0.0, 0.0], [1.0, 0.0, 0.0], [0.9, 0.0, 0.0], [0.85, 0.0, 0.0], [0.6, 0.0, 0.0]]
    R = [[[[1.0 if d == c else 0.0 for c in range(3)] for d in range(3)] for _ in range(n)] for _ in range(n)]
    F_ext = [[1.85, 0.0, 0.0], [1.45, 0.0, 0.0], [1.20, 0.0, 0.0], [1.05, 0.0, 0.0], [0.95, 0.0, 0.0], [-0.45, 0.0, 0.0]]
    alpha, w0, N = 0.35, 0.5, 40
    P = force_transition_prob(momentum_weight(w0, M_ref, e))
    M_star = neumann_partial_sum(P, R, alpha, N, F_ext)
    F_max = max(abs(x) for row in F_ext for x in row)
    M_peak = max(abs(x) for row in M_star for x in row)
    print(f"Max row-sum error (Step149): {max(abs(sum(r) - 1.0) for r in P):.2e}")
    print(f"Global ceiling check (Step148): M_peak={M_peak:.4f} <= F_max/alpha={F_max/alpha:.4f}")
    for name, vec in zip(stations, M_star):
        print(f"  {name:14s}: M*_x = {vec[0]:+.4f} m")
