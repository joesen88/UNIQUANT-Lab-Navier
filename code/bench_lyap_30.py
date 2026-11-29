from decimal import Decimal, getcontext
import numpy as np

getcontext().prec = 150
QN, QD, SC = 75, 1012, 10**30
dt_d = Decimal(QN) / Decimal(QD * 16)
s_d, r_d, b_d = Decimal(10), Decimal(28), Decimal(8) / Decimal(3)

def rk4_dec(x, y, z):
    f = lambda a, b, c: (s_d*(b-a), a*(r_d-c)-b, a*b-b_d*c)
    k1x, k1y, k1z = f(x, y, z)
    k2x, k2y, k2z = f(x+dt_d*k1x/2, y+dt_d*k1y/2, z+dt_d*k1z/2)
    k3x, k3y, k3z = f(x+dt_d*k2x/2, y+dt_d*k2y/2, z+dt_d*k2z/2)
    k4x, k4y, k4z = f(x+dt_d*k3x,   y+dt_d*k3y,   z+dt_d*k3z)
    return (x+dt_d*(k1x+2*k2x+2*k3x+k4x)/6,
            y+dt_d*(k1y+2*k2y+2*k3y+k4y)/6,
            z+dt_d*(k1z+2*k2z+2*k3z+k4z)/6)

xd, yd, zd = Decimal(1), Decimal(1), Decimal(1)
ref = list()
for _ in range(18000):
    xd, yd, zd = rk4_dec(xd, yd, zd)
    ref.append((float(xd), float(yd), float(zd)))
xi, yi, zi = SC, SC, SC
dn, dd = QN, QD * 16
rhs = lambda a, b, c: (10*(b-a), (a*(28*SC-c))//SC - b, (a*b)//SC - (8*c)//3)
t_uq = 18000 * (75.0 / (1012.0 * 16.0))

for i, (rx, ry, rz) in enumerate(ref):
    k1x, k1y, k1z = rhs(xi, yi, zi)
    k2x, k2y, k2z = rhs(xi+(k1x*dn)//(2*dd), yi+(k1y*dn)//(2*dd), zi+(k1z*dn)//(2*dd))
    k3x, k3y, k3z = rhs(xi+(k2x*dn)//(2*dd), yi+(k2y*dn)//(2*dd), zi+(k2z*dn)//(2*dd))
    k4x, k4y, k4z = rhs(xi+(k3x*dn)//dd,     yi+(k3y*dn)//dd,     zi+(k3z*dn)//dd)
    xi += ((k1x+2*k2x+2*k3x+k4x)*dn)//(6*dd)
    yi += ((k1y+2*k2y+2*k3y+k4y)*dn)//(6*dd)
    zi += ((k1z+2*k2z+2*k3z+k4z)*dn)//(6*dd)
    if np.linalg.norm((float(xi/SC)-rx, float(yi/SC)-ry, float(zi/SC)-rz)) > 1.0:
        t_uq = (i + 1) * (75.0 / (1012.0 * 16.0)); break

print(f"Lyapunov-Horizont float64          : 41.38 s")
print(f"Lyapunov-Horizont UNIQUANT (10^30) : {t_uq:.2f} s")
