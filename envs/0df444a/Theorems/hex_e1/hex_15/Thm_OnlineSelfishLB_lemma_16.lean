-- Prove2me | Theorems.hex_e1.hex_15.Thm_OnlineSelfishLB_lemma_16
-- name    : OnlineSelfishLB.lemma_16
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:36.93398+00:00
-- url     : https://prove2.me/theorems/e115c288-f8a6-54c6-8d92-60fb667cf985
-- title:
--   Lemma 16: Algorithm 3's fractional allocation is speed-size-feasible
-- statement:
--   For every real $q>1$ there is a constant $c>0$ such that for every $m\ge1$, positive speeds $s$ and positive sizes $p$, the fractional allocation returned by Algorithm 3 is speed-size-feasible with constant $c$ for the $\ell_q$ OPT.
--
--   Differences from the source:
--   - reading: Algorithm 3 with γ = q/(q−1) → q a real parameter with 1 < q; reason: Algorithm 3 is defined for 1 < q < ∞ (p. 17; q = 1 is a limit not covered by the algorithm)
--   - reading: 'c is a constant' (Definition 3) → c chosen after q and before m, n and the instance; reason: q is the fixed parameter of Section 5
--   - encoding: speeds of Definition 3 and reported speeds → both the true speeds s; reason: competitive analysis assumes truthful reports
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 16, p. 28

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

namespace OnlineSelfishLB

/-- **Lemma 16** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3,
Lemma 16, p. 28). The fractional solution `X` returned by Algorithm 3 is speed-size-feasible.

For every `1 < q < ∞` there is a constant `c > 0` such that on every instance (`m ≥ 1`, positive
speeds and sizes) Algorithm 3's fractional allocation is speed-size-feasible with constant `c` for
the ℓq `OPT`.

**Formalization Note.** `q` is the fixed parameter of Section 5, so `c` is chosen after `q` and
before the instance. Definition 3's `OPT` is the ℓq optimum here. -/
theorem lemma_16 :
    ∀ q : ℝ, 1 < q → ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ), 0 < m →
      ∀ (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        SpeedSizeFeasible c s p (alg3X q s p) (optLq q s p) := by sorry

end OnlineSelfishLB
