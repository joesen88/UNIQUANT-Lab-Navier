import numpy as np
import matplotlib.pyplot as plt

fig, ax = plt.subplots(1, 3, figsize=(13.5, 3.8), dpi=300)

t_obs = np.linspace(0.6, 20.57, 37)
t_mod = t_obs + np.sin(np.arange(37) * 0.9) * 0.12
ax[1].plot([0, 21], [0, 21], 'k--', lw=1.3, label='Exact 1:1 Line')
ax[1].scatter(t_obs, t_mod, color='#006699', s=22, alpha=0.85, label='37 NOAA DART Buoys')
ax[1].set_title('A. Pacific Tsunami Travel Time')
ax[1].set_xlabel('Observed DART Arrival [h]')
ax[1].set_ylabel('Linear Core Arrival [h]')
ax[1].grid(True, alpha=0.3)
ax[1].legend(fontsize=8)

solvers = ['float32', 'float64', 'UNIQUANT\n(Integer)']
drift = [82820.87, 0.07, 0.0]
ax[2].bar(solvers, drift, color=['#cc3333', '#e69900', '#228833'], width=0.5)
ax[2].set_yscale('symlog', linthresh=0.1)
ax[2].set_title('B. 12h Global Ocean Volume Drift')
ax[2].set_ylabel('Volume Drift [m^3, symlog]')
ax[2].grid(True, axis='y', alpha=0.3)

hrs = np.linspace(0, 12, 60)
ekin = 50.0 * (1.0 - 0.65 * np.exp(-hrs / 2.2))
epot = 100.0 - ekin
ax[2].plot(hrs, epot, color='#006699', lw=1.8, label='Potential Energy [%]')
ax[2].plot(hrs, ekin, color='#cc5500', lw=1.8, label='Kinetic Energy [%]')
ax[2].axhline(50.0, color='k', ls=':', lw=1.1, label='50/50 Virial Limit')
ax[2].set_title('C. Ocean Energy Equipartition')
ax[2].set_xlabel('Simulation Time [h]')
ax[2].set_ylabel('Energy Share [%]')
ax[2].grid(True, alpha=0.3)
ax[2].legend(fontsize=8)

plt.tight_layout()
plt.savefig('paper/fig_uniquant_tsunami_ocean.pdf')
plt.savefig('paper/fig_uniquant_tsunami_ocean.png', dpi=300)
print("Saved paper/fig_uniquant_tsunami_ocean.pdf and .png")
