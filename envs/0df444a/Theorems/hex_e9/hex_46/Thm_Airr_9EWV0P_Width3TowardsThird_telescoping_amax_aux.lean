-- Prove2me | Theorems.hex_e9.hex_46.Thm_Airr_9EWV0P_Width3TowardsThird_telescoping_amax_aux
-- name    : Airr_9EWV0P.Width3TowardsThird.telescoping_amax_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:25:48.146831+00:00
-- url     : https://prove2.me/theorems/e9464f8c-12bb-500f-adfa-21b235400de5
-- title:
--   Telescoping amax aux: Theorem 46 (Telescoping Concave-Monotone Grid with Upper Bound A_max):
-- statement:
--   Theorem 46 (Telescoping Concave-Monotone Grid with Upper Bound A_max):
--       When A in [A_min, A_max] (using A = p_{Q'}(a0~, c1) = p_{Q'}(c1, a0~) <= u_c(z'-g1)/z'^2),
--       strengthens Theorem 43 so that:
--         (Top)    A_max < g K  OR  0 < F1 (g K),
--         (Bot-a)  A_min <= g 0 -> F2 (S - g 0),
--         (Bot-b)  A_min <= g K -> F2 (S - A_min),
--         (Step k) for k < K, A_min <= g (k+1) -> g k <= A_max -> F1 (g k) <= 0 -> F2 (S - g (k+1))
--       already imply 0 < F1 A OR F2 (S - A) for EVERY A in [A_min, A_max]!
--       Specializing to K = 0 gives the 1-split A_max theorem (S5-2.2(ii-a));
--       specializing to K = 1 gives the 1-step A_max theorem (S5-2.2(ii-b)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.telescoping_amax_aux` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L903-L952

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.telescoping_amax_aux
    (F1 : Int → Int) (F2 : Int → Prop) (A_min A_max S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int)
    (hg : ∀ k, g k ≤ g (k + 1)) :
    ∀ (K : Nat) (A : Int),
      A_min ≤ A → A ≤ A_max → A ≤ g K → F1 A ≤ 0 →
      (A_min ≤ g 0 → F2 (S - g 0)) →
      (A_min ≤ g K → F2 (S - A_min)) →
      (∀ k, k < K → A_min ≤ g (k + 1) → g k ≤ A_max → F1 (g k) ≤ 0 → F2 (S - g (k + 1))) →
      F2 (S - A) := by sorry
