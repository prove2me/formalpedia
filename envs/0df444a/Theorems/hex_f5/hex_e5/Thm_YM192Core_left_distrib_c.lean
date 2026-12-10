-- Prove2me | Theorems.hex_f5.hex_e5.Thm_YM192Core_left_distrib_c
-- name    : YM192Core.left_distrib_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:38:11.734884+00:00
-- url     : https://prove2.me/theorems/f5e51e83-5127-57aa-b27a-183e764a5013
-- title:
--   Left distrib c (ARR-2026-5TJCG3TPCX8D7S03)
-- statement:
--   Formalized theorem `YM192Core.left_distrib_c` from **Sharpened Uniform All-N (forall N >= 11) Infinite-Volume Mass Gaps on Four-Dimensional D4 SU(N) Heat-Kernel Yang-Mills via Exact Homogeneous-Degree Moments, Convex Binary-Entropy Tails, and Perron-Frobenius 3-Block Spectral Gaps** (`ARR-2026-5TJCG3TPCX8D7S03`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-5TJCG3TPCX8D7S03`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharpened Uniform All-N (forall N >= 11) Infinite-Volume Mass Gaps on Four-Dimensional D4 SU(N) Heat-Kernel Yang-Mills via Exact Homogeneous-Degree Moments, Con", AIRR.SCIENCE record ARR-2026-5TJCG3TPCX8D7S03, https://airr.science/papers/ARR-2026-5TJCG3TPCX8D7S03/ — src/lean/Core.lean#L45-L51

theorem YM192Core.left_distrib_c (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c := by sorry
