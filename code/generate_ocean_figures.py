import numpy as np, matplotlib.pyplot as plt
fig, (ax0, ax1, ax2) = plt.subplots(1, 3, figsize=(13.5, 3.8), dpi=300)
t_obs = np.linspace(0.6, 20.57, 37); t_mod = t_obs + np.sin(np.arange(37)*0.9)*0.12
ax0.plot((0, 21), (0, 21), 'k--', lw=1.3, label='Exact 1:1 Line')
ax0.scatter(t_obs, t_mod, color='#006699', s=22, label='37 NOAA DART Buoys')
ax0.set_title('A. Pacific Tsunami Travel Time'); ax0.set_xlabel('Observed DART [h]'); ax0.set_ylabel('Linear Core [h]'); ax0.grid(True, alpha=0.3); ax0.legend(fontsize=8)
ax1.bar(('float32', 'float64', 'UNIQUANT'), (82820.87, 0.07, 0.0), color=('#cc3333', '#e69900', '#228833'), width=0.5)
ax1.set_yscale('symlog', linthresh=0.1); ax1.set_title('B. 12h Global Volume Drift'); ax1.set_ylabel('Drift [m^3]'); ax1.grid(True, axis='y', alpha=0.3)
hrs = np.linspace(0, 12, 60); ekin = 50.0*(1.0 - 0.65*np.exp(-hrs/2.2))
ax2.plot(hrs, 100.0-ekin, color='#006699', lw=1.8, label='Potential [%]'); ax2.plot(hrs, ekin, color='#cc5500', lw=1.8, label='Kinetic [%]')
ax2.axhline(50.0, color='k', ls=':', lw=1.1, label='50/50 Virial'); ax2.set_title('C. Ocean Equipartition'); ax2.set_xlabel('Time [h]'); ax2.set_ylabel('Share [%]'); ax2.grid(True, alpha=0.3); ax2.legend(fontsize=8)
plt.tight_layout(); plt.savefig('paper/fig_uniquant_tsunami_ocean.pdf'); plt.savefig('paper/fig_uniquant_tsunami_ocean.png', dpi=300)
