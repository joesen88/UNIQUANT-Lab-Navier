from decimal import Decimal, getcontext
import numpy as np

getcontext().prec = 120
QN, QD, SC = 75, 1012, 10**18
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
for _ in range(12000):
    xd, yd, zd = rk4_dec(xd, yd, zd)
    ref.append((float(xd), float(yd), float(zd)))
def run_fl(dtype):
    dt = dtype(75.0 / (1012.0 * 16.0))
    x, y, z = dtype(1.0), dtype(1.0), dtype(1.0)
    f = lambda a, b, c: (dtype(10)*(b-a), a*(dtype(28)-c)-b, a*b-(dtype(8)/dtype(3))*c)
    for i, (rx, ry, rz) in enumerate(ref):
        k1x, k1y, k1z = f(x, y, z)
        k2x, k2y, k2z = f(x+dtype(0.5)*dt*k1x, y+dtype(0.5)*dt*k1y, z+dtype(0.5)*dt*k1z)
        k3x, k3y, k3z = f(x+dtype(0.5)*dt*k2x, y+dtype(0.5)*dt*k2y, z+dtype(0.5)*dt*k2z)
        k4x, k4y, k4z = f(x+dt*k3x, y+dt*k3y, z+dt*k3z)
        x += (dt/dtype(6))*(k1x+dtype(2)*k2x+dtype(2)*k3x+k4x)
        y += (dt/dtype(6))*(k1y+dtype(2)*k2y+dtype(2)*k3y+k4y)
        z += (dt/dtype(6))*(k1z+dtype(2)*k2z+dtype(2)*k3z+k4z)
        if np.linalg.norm((float(x)-rx, float(y)-ry, float(z)-rz)) > 1.0:
            return (i + 1) * (75.0 / (1012.0 * 16.0))
    return 12000 * (75.0 / (1012.0 * 16.0))
xi, yi, zi = SC, SC, SC
dn, dd = QN, QD * 16
rhs = lambda a, b, c: (10*(b-a), (a*(28*SC-c))//SC - b, (a*b)//SC - (8*c)//3)
t_uq = 12000 * (75.0 / (1012.0 * 16.0))
for i, (rx, ry, rz) in enumerate(ref):
    k1x, k1y, k1z = rhs(xi, yi, zi)
    k2x, k2y, k2z = rhs(xi+(k1x*dn)//(2*dd), yi+(k1y*dn)//(2*dd), zi+(k1z*dn)//(2*dd))
    k3x, k3y, k3z = rhs(xi+(k2x*dn)//(2*dd), yi+(k2y*dn)//(2*dd), zi+(k2z*dn)//(2*dd))
    k4x, k4y, k4z = rhs(xi+(k3x*dn)//dd,     yi+(k3y*dn)//dd,     zi+(k3z*dn)//dd)
    xi += ((k1x+2*k2x+2*k3x+k4x)*dn)//(6*dd)
    yi += ((k1y+2*k2y+2*k3y+k4y)*dn)//(6*dd)
    zi += ((k1z+2*k2z+2*k3z+k4z)*dn)//(6*dd)
    if np.linalg.norm((xi/SC-rx, yi/SC-ry, zi/SC-rz)) > 1.0:
        t_uq = (i + 1) * (75.0 / (1012.0 * 16.0)); break

print(f"Lyapunov-Horizont float32          : {run_fl(np.float32):.2f} s")
print(f"Lyapunov-Horizont float64          : {run_fl(np.float64):.2f} s")
print(f"Lyapunov-Horizont UNIQUANT (10^18) : {t_uq:.2f} s")
