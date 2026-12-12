-- Prove2me | Theorems.hex_e6.hex_a9.Thm_ShapiroKaramataAczelVascGeometry_sum1_add
-- name    : ShapiroKaramataAczelVascGeometry.sum1_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:09:45.787173+00:00
-- url     : https://prove2.me/theorems/e6a9f4ea-23d4-591c-8217-fe2cce75acf9
-- title:
--   Sum1 add (ARR-2026-0ECR78DGJ99QFTM1)
-- statement:
--   Formalized theorem `ShapiroKaramataAczelVascGeometry.sum1_add` from **Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Towers, Aczel-Bellman-Popoviciu Lorentzian Cones, Rado-Popoviciu Mean Gaps, and Vasc-Schur-Motzkin Positivity Certificates** (`ARR-2026-0ECR78DGJ99QFTM1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L88-L91

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.sum1_add (f g : Nat → Int) :
    ∀ n : Nat, sum1 (fun i => f i + g i) n = sum1 f n + sum1 g n := by sorry
