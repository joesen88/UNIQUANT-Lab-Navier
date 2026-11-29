import numpy as np

def solve_pipe_network():
    # 5 Knoten, 6 Rohre (src, dst, Leitwert G)
    edges = ((0, 1, 12), (0, 2, 8), (1, 2, 10), (1, 3, 9), (2, 4, 11), (3, 4, 7))
    H = np.array([100.0, 80.0, 80.0, 60.0, 40.0])  # Knoten 0=Hochbehaelter (100), Knoten 4=Abnehmer (40)
    for _ in range(200):
        for v in (1, 2, 3):
            num = sum(G * (H[u] if w == v else H[w]) for u, w, G in edges if u == v or w == v)
            den = sum(G for u, w, G in edges if u == v or w == v)
            H[v] = num / den
    flux = np.zeros(5)
    for u, w, G in edges:
        q = G * (H[u] - H[w])
        flux[u] -= q; flux[w] += q
    print(f"Knotendruecke H: {np.round(H, 2).tolist()}")
    print(f"Innere Knotenbilanz (soll 0): {np.round(flux[1:4], 12).tolist()}, Gesamtbilanz: {flux.sum():.2e}")

def run_joukowsky_surge(n=20, a_wave=1000, g_acc=10, u0=2):
    # Linearer Wellenpaket-Walk (a+, a-) bei ploetzlichem Ventilschluss am rechten Ende
    ap = [u0 * a_wave // g_acc for _ in range(n)]
    am = [0 for _ in range(n)]
    peak_dH = 0
    for step in range(40):
        nap = [0 for _ in range(n)]
        nam = [0 for _ in range(n)]
        for i in range(n):
            if i + 1 < n: nap[i + 1] = ap[i]
            else: nam[i] = ap[i]  # Geschlossenes Ventil -> Reflexion (+dH)
            if i - 1 >= 0: nam[i - 1] = am[i]
            else: nap[i] = 0      # Offener Hochbehaelter -> Druckausgleich
        ap, am = nap, nam
        peak_dH = max(peak_dH, max(ap[i] + am[i] - (u0 * a_wave // g_acc) for i in range(n)))
    print(f"Joukowsky-Druckstoss (a={a_wave} m/s, du={u0} m/s): Peak dH = {peak_dH} m (Soll = {a_wave*u0//g_acc} m)")

if __name__ == "__main__":
    solve_pipe_network()
    run_joukowsky_surge()
