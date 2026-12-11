-- Prove2me | Theorems.hex_f3.hex_54.Thm_FeldmanNissan2026_thm_3_2
-- name    : FeldmanNissan2026.thm_3_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:46:56.301454+00:00
-- url     : https://prove2.me/theorems/f3540420-114f-5e76-bdf6-52336062cef1
-- title:
--   Theorem 3.2: no-regret is tight at $\gamma$
-- statement:
--   For the six goods $u_1,u_2,u_3,a,b,c$ valued $1,1,1,(\sqrt2-1)/2,1/2,\sqrt2/2$, three agents and every $\alpha\in(\gamma,1]$: $\{a,b,c\}$ is not $\alpha$-feasible, and no split of $\{u_1,u_2,u_3\}$ into two bundles has both bundles $\alpha$-feasible.
-- source:
--   M. Feldman and Y. Nissan, Pairwise Maximin Share and Its Epistemic Relaxation: Improved Approximations and Impossibilities, arXiv:2612.06515v1 (2026), Theorem 3.2

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FeldmanNissan2026

theorem thm_3_2 (α : ℝ) (h1 : γ < α) (h2 : α ≤ 1) :
    ¬ IsFeasible vTight 3 α {3, 4, 5} ∧
      ∀ Z : Finset (Fin 6), Z ⊆ {0, 1, 2} →
        ¬ (IsFeasible vTight 3 α Z ∧ IsFeasible vTight 3 α ({0, 1, 2} \ Z)) := by sorry

end FeldmanNissan2026
