import math

SC, QN, QD = 10**15, 75, 1012
dn, dd = QN, QD * 16

def sdiv(a, b):
    return int(round(a / b)) if abs(a) < 10**15 else (a // b if a >= 0 else -((-a) // b))

def step_uq(x, y, vx, vy, sgn=1):
    d = sgn * dn
    r2 = (x*x + y*y) // SC
    r3 = (r2 * math.isqrt(r2 * SC)) // SC
    ax, ay = -(x * SC) // r3, -(y * SC) // r3
    vx2, vy2 = vx + (ax * d) // (2 * dd), vy + (ay * d) // (2 * dd)
    x2, y2 = x + (vx2 * d) // dd, y + (vy2 * d) // dd
    r2n = (x2*x2 + y2*y2) // SC
    r3n = (r2n * math.isqrt(r2n * SC)) // SC
    axn, ayn = -(x2 * SC) // r3n, -(y2 * SC) // r3n
    return x2, y2, vx2 + (axn * d) // (2 * dd), vy2 + (ayn * d) // (2 * dd)

x, y, vx, vy = SC, 0, 0, SC
e0 = 0.5*(vx/SC)**2 - 1.0/math.hypot(x/SC, y/SC)
for _ in range(100_000): x, y, vx, vy = step_uq(x, y, vx, vy, 1)
e1 = 0.5*((vx/SC)**2 + (vy/SC)**2) - 1.0/math.hypot(x/SC, y/SC)
print(f"Kepler Energie-Drift (100k Steps) : {abs(e1 - e0):.3e}")
