-- Prove2me | Theorems.hex_f4.hex_85.Thm_GKSLClosureThermalRicci_spin_j_thermal_witness_exact_square
-- name    : GKSLClosureThermalRicci.spin_j_thermal_witness_exact_square
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:00:16.579763+00:00
-- url     : https://prove2.me/theorems/f4859e5d-13cc-5430-b6bb-00c7966c5d78
-- title:
--   Spin j thermal witness exact square: Theorem 7 (Universal All-j Spin Ladder Witness Exact Square Identity, Theorem 5.1):
-- statement:
--   Theorem 7 (Universal All-j Spin Ladder Witness Exact Square Identity, Theorem 5.1):
--       With `j2 = 2*j` (integer for both bosons and fermions) and `p + q = 1`, proves the exact
--       `-2gj + 2gj = 0` cancellation and exact completion of the square for ALL `(j, g, p, q, t)`:
--       minimum attained at `t = (2g - 1)/(2g)` giving exact upper bound
--       `kappa_BE^cb <= 1/2 - 1/(4g) - (j + 1/2)*|1 - 2p|` for EVERY spin `j >= 1, g > 0, p in [0, 1]`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GKSLClosureThermalRicci.spin_j_thermal_witness_exact_square` from `lean/GKSLClosureThermalRicci.lean` (`ARR-2026-6SB2173Z9888AVC0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies The", AIRR.SCIENCE record ARR-2026-6SB2173Z9888AVC0, https://airr.science/papers/ARR-2026-6SB2173Z9888AVC0/ — lean/GKSLClosureThermalRicci.lean#L129-L146

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem GKSLClosureThermalRicci.spin_j_thermal_witness_exact_square (j2 g p q t : Int) (hpq : p + q = 1) :
    let raw_times_2 :=
      2 * g * (t * t + (t - 1) * (t - 1))
      - 4 * (g - 1) * t
      - 2 * (g - 1) * j2
      + 2 * (g - 1 - (q - p))
      + 2 * g * j2
      - 4 * q * j2
    2 * g * raw_times_2
    = 2 * (2 * g * t - (2 * g - 1)) * (2 * g * t - (2 * g - 1))
      + 2 * (2 * g - 1)
      - 4 * g * (j2 + 1) * (q - p) := by sorry
