-- Prove2me | Theorems.hex_e6.hex_bd.Thm_StableFairRandom_fractional_exchange_slopes
-- name    : StableFairRandom.fractional_exchange_slopes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:22.903987+00:00
-- url     : https://prove2.me/theorems/e6bd7cff-595f-55dd-a12a-6ee630e13268
-- title:
--   Fractional exchange with supporting utility slopes
-- statement:
--   Let $g$ be a normalized-domain M♮-concave valuation on a finite ground set, with $0$ in its effective domain and all effective bundles in the integer box $[0,q]^E$. Add an outside coordinate so every lifted bundle has total zero. Take fractional bundles $x,y$ with finite concave-closure utilities $U,V$. For any coordinate $a$ larger in the lift of $x$ than in the lift of $y$, there is a coordinate $b$ with the reverse strict ordering. Write $h=\chi_a-\chi_b$, with zero vector for the outside coordinate. There are real slopes $d,f$ with $d+f\ge0$ and a positive radius such that throughout the interval $0\le r\le r_0$,
--   $$\bar g(x-rh)\ge U+rd,\qquad \bar g(y+rh)\ge V+rf.$$
--   These individual bounds imply continuous exchange and allow one side's optimality to restrict the direction of change on the other side.
-- source:
--   Imamura and Kawase, arXiv:2606.18574v2, Appendix A, Theorem A.4 and the preceding real exchange axiom, pp. 27–28. The separate affine bounds refine the sum inequality by tracking the gains from a single integer exchange.

import Mathlib
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave

namespace StableFairRandom
open ConstrainedTrading
theorem fractional_exchange_slopes {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) (g : (E → ℤ) → WithBot ℝ) (hb : DomInBox q g) (h0 : g 0 ≠ ⊥)
    (hg : MNatConcave g) (x y : E → ℝ) (hx : concaveExt g x ≠ ⊥) (hy : concaveExt g y ≠ ⊥)
    (a : Option E) (ha : (Option.elim' (-∑ e, y e) y) a < (Option.elim' (-∑ e, x e) x) a) :
    ∃ (b : Option E) (s U V d f : ℝ), (Option.elim' (-∑ e, x e) x) b < (Option.elim' (-∑ e, y e) y) b ∧ 0 < s ∧
      concaveExt g x = ↑U ∧ concaveExt g y = ↑V ∧ 0 ≤ d+f ∧ ∀ r, 0 ≤ r → r ≤ s →
      ((U+r*d : ℝ) : EReal) ≤ concaveExt g (x - r • (chiOpt a - chiOpt b)) ∧
      ((V+r*f : ℝ) : EReal) ≤ concaveExt g (y + r • (chiOpt a - chiOpt b)) := by sorry
end StableFairRandom
