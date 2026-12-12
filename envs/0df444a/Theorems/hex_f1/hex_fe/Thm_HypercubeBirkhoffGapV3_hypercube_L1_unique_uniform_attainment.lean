-- Prove2me | Theorems.hex_f1.hex_fe.Thm_HypercubeBirkhoffGapV3_hypercube_L1_unique_uniform_attainment
-- name    : HypercubeBirkhoffGapV3.hypercube_L1_unique_uniform_attainment
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:28:23.81361+00:00
-- url     : https://prove2.me/theorems/f1fe4711-8ee5-586b-a322-ac65e20a3265
-- title:
--   Hypercube L1 unique uniform attainment
-- statement:
--   Theorem 2c (Exact `L = 1` Discriminant Identity & Unique Uniform-Weight Attainment for BOTH `β > 0` and `β < 0`):
--       For `A = [[w0*a, w0*b], [w1*b, w1*a]]` (`w0, w1, a, b > 0`), `tr = (w0+w1)*a`, `det = w0*w1*(a^2 - b^2)`,
--       `disc = tr^2 - 4*det`:
--         `a^2 * disc - b^2 * tr^2 = a^2 * (a^2 - b^2) * (w0 - w1)^2`!
--       - For `a > b` (`β > 0`): `b^2 * tr^2 <= a^2 * disc` (equality iff `w0 = w1`), so `λ_2/λ_1 <= (a-b)/(a+b) = tanh β`
--         with equality IF AND ONLY IF `w0 = w1`!
--       - For `a < b` (`β < 0`): `a^2 * disc <= b^2 * tr^2` (equality iff `w0 = w1`), so `|λ_2|/λ_1 <= (b-a)/(b+a) = tanh|β|`
--         with equality IF AND ONLY IF `w0 = w1`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeBirkhoffGapV3.hypercube_L1_unique_uniform_attainment` from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L653-L726

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.hypercube_L1_unique_uniform_attainment (w0 w1 a b : Int)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (ha : 0 < a) (hb : 0 < b) :
    let tr := (w0 + w1) * a
    let det := w0 * w1 * (a * a - b * b)
    let disc := tr * tr - 4 * det
    a * a * disc - b * b * (tr * tr) = a * a * (a * a - b * b) * ((w0 - w1) * (w0 - w1)) ∧
    0 < tr ∧
    (b < a → 0 < det ∧ b * b * (tr * tr) ≤ a * a * disc ∧ (b * b * (tr * tr) = a * a * disc ↔ w0 = w1)) ∧
    (a < b → det < 0 ∧ a * a * disc ≤ b * b * (tr * tr) ∧ (a * a * disc = b * b * (tr * tr) ↔ w0 = w1)) := by sorry
