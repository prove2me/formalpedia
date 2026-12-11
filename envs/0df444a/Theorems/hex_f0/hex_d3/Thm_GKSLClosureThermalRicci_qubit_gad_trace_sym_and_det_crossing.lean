-- Prove2me | Theorems.hex_f0.hex_d3.Thm_GKSLClosureThermalRicci_qubit_gad_trace_sym_and_det_crossing
-- name    : GKSLClosureThermalRicci.qubit_gad_trace_sym_and_det_crossing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:59:52.028164+00:00
-- url     : https://prove2.me/theorems/f0d36d16-ad06-5420-817a-47b617d68dcd
-- title:
--   Qubit gad trace sym and det crossing: Theorem 4 (Qubit GAD + g*sigma_z Exact Trace Symmetry & Phase Crossing at `g = 1/4`, Thm 4.1):
-- statement:
--   Theorem 4 (Qubit GAD + g*sigma_z Exact Trace Symmetry & Phase Crossing at `g = 1/4`, Thm 4.1):
--       With `s = p + q` (so `r = p/s, 1-r = q/s`) and homogeneous `g_h = g * s`:
--         - The cleared trace `tr_num(p, q)` of `M_GAD(p/s, g_h/s)` is identically symmetric in `p <-> q`.
--         - The cleared determinant difference factors identically as
--           `det_num(p, q) - det_num(q, p) = 4 * g_h * (p - q) * (s - 4 * g_h)`,
--           vanishing identically at `g = 1/4` (`4 g_h = s`) and changing sign across `g = 1/4`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GKSLClosureThermalRicci.qubit_gad_trace_sym_and_det_crossing` from `lean/GKSLClosureThermalRicci.lean` (`ARR-2026-6SB2173Z9888AVC0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies The", AIRR.SCIENCE record ARR-2026-6SB2173Z9888AVC0, https://airr.science/papers/ARR-2026-6SB2173Z9888AVC0/ — lean/GKSLClosureThermalRicci.lean#L87-L99

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem GKSLClosureThermalRicci.qubit_gad_trace_sym_and_det_crossing (p q g : Int) :
    let tr_num (a b : Int) := 2 * g * (3 * (a + b) - 2 * a) + (8 * g * g + 4 * g * a + a * b)
    let det_num (a b : Int) :=
      (3 * (a + b) - 2 * a) * (8 * g * g + 4 * g * a + a * b) - 2 * a * b * b
    (tr_num p q = tr_num q p) ∧
    (det_num p q - det_num q p = 4 * g * (p - q) * ((p + q) - 4 * g)) := by sorry
