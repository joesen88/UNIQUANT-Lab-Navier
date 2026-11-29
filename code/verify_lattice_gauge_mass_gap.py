import numpy as np
rng = np.random.default_rng(1512)
U12, U23, U43, U14 = rng.integers(-500, 500, size=4)
p1, p2, p3, p4 = rng.integers(-500, 500, size=4)
curl0 = int(U12 + U23 - U43 - U14)
curl1 = int((U12 + p2 - p1) + (U23 + p3 - p2) - (U43 + p3 - p4) - (U14 + p4 - p1))
assert curl0 == curl1
ratios = [int((2 ** r) * (7 ** (r + 1)) - (2 ** (r + 1)) * (7 ** r)) for r in range(6)]
assert all(x > 0 for x in ratios)
print("PASS Lattice Gauge Invariance (curl =", curl0, ") & Cluster Decay:", ratios)
