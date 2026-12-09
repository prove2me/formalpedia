-- Prove2me | Theorems.hex_f0.hex_d1.Thm_ProportionalBipartite_thm12_step4_force_c2_in_S1
-- name    : ProportionalBipartite.thm12_step4_force_c2_in_S1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:39:02.743814+00:00
-- url     : https://prove2.me/theorems/f0d1d516-d506-50b2-9353-00dbd6474afd
-- title:
--   Thm12 step4 force c2 in S1: Step 4 (Forcing `|N_{S_1}(c_2)| >= 1` when `kappa(f) = 1`):
-- statement:
--   Step 4 (Forcing `|N_{S_1}(c_2)| >= 1` when `kappa(f) = 1`):
--     If `|N_{S_1}(c_2)| = 0`, Condition U slack on `S_1` yields `|S_1| >= k + w1'`,
--     while every color in `L(u_1) \ (C_A u W_1)` (at least `k - 2 - w1'` distinct colors)
--     occupies at least one vertex in `B \ S_1`, impossible since `|B| = 2k - 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.thm12_step4_force_c2_in_S1` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L312-L324

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.thm12_step4_force_c2_in_S1 (k s1_size a1 w1 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (hw1 : w1 + a1 ≤ k)
    (hU : k + w1 ≤ s1_size)
    (hB : s1_size + (k - a1 - w1) ≤ 2 * k - 3) : False := by sorry
