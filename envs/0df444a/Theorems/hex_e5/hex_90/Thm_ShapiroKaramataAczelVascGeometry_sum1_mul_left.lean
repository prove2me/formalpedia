-- Prove2me | Theorems.hex_e5.hex_90.Thm_ShapiroKaramataAczelVascGeometry_sum1_mul_left
-- name    : ShapiroKaramataAczelVascGeometry.sum1_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:09:51.687401+00:00
-- url     : https://prove2.me/theorems/e590b042-3cd0-5695-bb31-a7af9f61d06c
-- title:
--   Sum1 mul left (ARR-2026-0ECR78DGJ99QFTM1)
-- statement:
--   Formalized theorem `ShapiroKaramataAczelVascGeometry.sum1_mul_left` from **Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Towers, Aczel-Bellman-Popoviciu Lorentzian Cones, Rado-Popoviciu Mean Gaps, and Vasc-Schur-Motzkin Positivity Certificates** (`ARR-2026-0ECR78DGJ99QFTM1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L93-L96

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.sum1_mul_left (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sum1 f n = sum1 (fun i => c * f i) n := by sorry
