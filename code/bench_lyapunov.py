from decimal import Decimal, getcontext
import numpy as np

getcontext().prec = 100
QN, QD, SC = 75, 1012, 10**12
dt_d = Decimal(QN) / Decimal(QD * 16)
s_d, r_d, b_d = Decimal(10), Decimal(28), Decimal(8) / Decimal(3)

def rk4_dec(x, y, z):
    f = lambda a, b, c: (s_d*(b-a), a*(r_d-c)-b, a*b-b_d*c)
    k1 = f(x, y, z)
    k2 = f(x+dt_d*k1[0]/2, y+dt_d*k1[1]/2, z+dt_d*k1[2]/2)
    k3 = f(x+dt_d*k2[0]/2, y+dt_d*k2[1]/2, z+dt_d*k2[2]/2)
    k4 = f(x+dt_d*k3[0],   y+dt_d*k3[1],   z+dt_d*k3[2])
    return (x+dt_d*(k1[0]+2*k2[0]+2*k3[0]+k4[0])/6,
            y+dt_d*(k1[1]+2*k2[1]+2*k3[1]+k4[1])/6,
            z+dt_d*(k1[2]+2*k2[2]+2*k3[2]+k4[2])/6)

xd, yd, zd = Decimal(1), Decimal(1), Decimal(1)
ref = []
for _ in range(9000): # t ≈ 41.7 s
    xd, yd, zd = rk4_dec(xd, yd, zd)
    ref.append((float(xd), float(yd), float(zd)))
def run_fl(dtype):
    dt = dtype(75.0 / (1012.0 * 16.0))
    x, y, z = dtype(1.0), dtype(1.0), dtype(1.0)
    f = lambda a, b, c: (dtype(10)*(b-a), a*(dtype(28)-c)-b, a*b-(dtype(8)/dtype(3))*c)
    for i, r in enumerate(ref):
        k1 = f(x, y, z)
        k2 = f(x+dtype(0.5)*dt*k1[0], y+dtype(0.5)*dt*k1[1], z+dtype(0.5)*dt*k1[2])
        k3 = f(x+dtype(0.5)*dt*k2[0], y+dtype(0.5)*dt*k2[1], z+dtype(0.5)*dt*k2[2])
        k4 = f(x+dt*k3[0], y+dt*k3[1], z+dt*k3[2])
        x += (dt/dtype(6))*(k1[0]+dtype(2)*k2[0]+dtype(2)*k3[0]+k4[0])
        y += (dt/dtype(6))*(k1[1]+dtype(2)*k2[1]+dtype(2)*k3[1]+k4[1])
        z += (dt/dtype(6))*(k1[2]+dtype(2)*k2[2]+dtype(2)*k3[2]+k4[2])
        if np.linalg.norm((float(x)-r[0], float(y)-r[1], float(z)-r[2])) > 1.0:
            return (i + 1) * (75.0 / (1012.0 * 16.0))
    return 9000 * (75.0 / (1012.0 * 16.0))

xi, yi, zi = SC, SC, SC
dn, dd = QN, QD * 16
rhs = lambda a, b, c: (10*(b-a), (a*(28*SC-c))//SC - b, (a*b)//SC - (8*c)//3)
t_uq = 9000 * (75.0 / (1012.0 * 16.0))
for i, r in enumerate(ref):
    k1 = rhs(xi, yi, zi)
    k2 = rhs(xi+(k1[0]*dn)//(2*dd), yi+(k1[1]*dn)//(2*dd), zi+(k1[2]*dn)//(2*dd))
    k3 = rhs(xi+(k2[0]*dn)//(2*dd), yi+(k2[1]*dn)//(2*dd), zi+(k2[2]*dn)//(2*dd))
    k4 = rhs(xi+(k3[0]*dn)//dd,     yi+(k3[1]*dn)//dd,     zi+(k3[2]*dn)//dd)
    xi += ((k1[0]+2*k2[0]+2*k3[0]+k4[0])*dn)//(6*dd)
    yi += ((k1[1]+2*k2[1]+2*k3[1]+k4[1])*dn)//(6*dd)
    zi += ((k1[2]+2*k2[2]+2*k3[2]+k4[2])*dn)//(6*dd)
    if np.linalg.norm((xi/SC-r[0], yi/SC-r[1], zi/SC-r[2])) > 1.0:
        t_uq = (i + 1) * (75.0 / (1012.0 * 16.0)); break

print(f"Vorhersage-Horizont float32       : {run_fl(np.float32):.2f} s")
print(f"Vorhersage-Horizont float64       : {run_fl(np.float64):.2f} s")
print(f"Vorhersage-Horizont UNIQUANT 128b : {t_uq:.2f} s")
