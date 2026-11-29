#!/usr/bin/env bash
set -e
(cd lean4 && lake build)
python3 code/lattice3d_1512_simulator.py
python3 code/channel3d_1512_benchmark.py
python3 code/obstacle3d_1512_benchmark.py
python3 code/dike_seepage_1512_benchmark.py
python3 code/pipe_network_surge_1512.py
