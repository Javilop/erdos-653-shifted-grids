#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B checks/comparison.py
python3 -B checks/geometry.py
python3 -B checks/midpoints.py
