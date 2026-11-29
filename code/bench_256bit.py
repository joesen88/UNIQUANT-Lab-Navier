from decimal import Decimal, getcontext
import numpy as np

getcontext().prec = 120
QN, QD, SC = 75, 1012, 10**36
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
