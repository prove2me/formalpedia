-- Prove2me | Theorems.hex_eb.hex_0a.Thm_ShapiroKaramataAczelVascGeometry_rado_incremental_amgm_n4_sos
-- name    : ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n4_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:11:56.139935+00:00
-- url     : https://prove2.me/theorems/eb0a9224-3956-55c6-ba3f-701371e5e311
-- title:
--   Rado incremental amgm n4 sos: **Theorem 19** (`rado_incremental_amgm_n4_sos`):
-- statement:
--   **Theorem 19** (`rado_incremental_amgm_n4_sos`):
--       Exact Rado (1935) `n = 4` additive incremental AM-GM tower identity (`4*(A₄ - G₄) ≥ 3*(A₃ - G₃)`
--       with `d = W^4`, `G₃ = T^4`, `G₄ = T^3*W`):
--       `W^4 + 3*T^4 - 4*T^3*W = (W - T)^2 * (W^2 + 2*W*T + 3*T^2) ≥ 0`,
--       with exact biconditional equality iff `W = T` for `W, T > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n4_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L835-L859

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n4_sos (W T : Int) (hW : 0 < W) (hT : 0 < T) :
    W ^ 4 + 3 * T ^ 4 - 4 * T ^ 3 * W = (W - T) ^ 2 * (W ^ 2 + 2 * W * T + 3 * T ^ 2) ∧
    4 * T ^ 3 * W ≤ W ^ 4 + 3 * T ^ 4 ∧
    (W ^ 4 + 3 * T ^ 4 = 4 * T ^ 3 * W ↔ W = T) := by sorry
