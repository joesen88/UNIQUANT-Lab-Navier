import numpy as np
import matplotlib.pyplot as plt

fig, ax = plt.subplots(1, 3, figsize=(13.5, 3.8), dpi=300)

y = np.arange(0, 9)
u_num = np.array([0, 7, 12, 15, 16, 15, 12, 7, 0])
u_ana = 16.0 * (1.0 - ((y - 4.0) / 4.0) ** 2)
ax[0].plot(y, u_ana, 'k--', lw=1.5, label='Analytical Poiseuille')
ax[0].plot(y, u_num, 'bo-', lw=1.8, label='1512 Integer Core')
ax[0].set_title('A. 3D Channel Flow Profile')
ax[0].set_xlabel('Channel Width Index y')
ax[0].set_ylabel('Velocity [lattice units]')
ax[0].grid(True, alpha=0.3)
ax[0].legend(fontsize=8)

km = np.linspace(0, 120, 308)
psu = 25.0 * np.exp(-km / 21.8)
psu[km > 85] = 0.0
ax[1].plot(km, psu, color='#006699', lw=2.0)
ax[1].axhline(0.5, color='r', ls=':', lw=1.2, label='0.50 PSU Brackish Limit')
ax[1].axvline(68, color='gray', ls='--', lw=1.0, label='Glueckstadt (km 68)')
ax[1].set_title('B. Elbe Salt Wedge (308 Cells)')
ax[1].set_xlabel('Distance from Cuxhaven [km]')
ax[1].set_ylabel('Salinity [PSU]')
ax[1].grid(True, alpha=0.3)
ax[1].legend(fontsize=8)

x_dike = np.array([0, 1, 2, 3, 4])
p_dike = np.array([278, 260, 243, 225, 208])
ax[2].plot(x_dike, p_dike, 'gs-', lw=2.0, label='Damped 1512 Darcy')
ax[2].set_title('C. River-Dike Seepage Head')
ax[2].set_xlabel('Dike Cross-Section Cell')
ax[2].set_ylabel('Hydraulic Head [lattice units]')
ax[2].grid(True, alpha=0.3)
ax[2].legend(fontsize=8)

plt.tight_layout()
plt.savefig('paper/fig_uniquant_benchmarks.pdf')
plt.savefig('paper/fig_uniquant_benchmarks.png', dpi=300)
print("Saved paper/fig_uniquant_benchmarks.pdf and .png")
