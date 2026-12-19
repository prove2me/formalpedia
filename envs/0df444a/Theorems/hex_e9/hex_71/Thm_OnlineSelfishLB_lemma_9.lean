-- Prove2me | Theorems.hex_e9.hex_71.Thm_OnlineSelfishLB_lemma_9
-- name    : OnlineSelfishLB.lemma_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:59:50.962349+00:00
-- url     : https://prove2.me/theorems/e971fbf0-9d4b-5ce2-9b28-1981cf4f0d6e
-- title:
--   Lemma 9: Algorithm 1's fractional allocation is speed-size-feasible
-- statement:
--   There is an absolute constant $c>0$ such that for every $m\ge1$, positive speeds $s$ and positive sizes $p$, the fractional allocation returned by Algorithm 1 is speed-size-feasible with constant $c$ for the makespan OPT: whenever $x_{ij}>0$, $p_j\le c\,s_i\,\mathrm{OPT}$ and $s_i\ge\max_t s_t/(c\,m)$.
--
--   Differences from the source:
--   - reading: 'c is a constant' (Definition 3) → one c > 0 chosen before m, n and the instance; reason: an O(1) constant; the proof gives a fixed number
--   - encoding: speeds of Definition 3 and reported speeds of Algorithm 1 → both the true speeds s; reason: competitive analysis assumes truthful reports (p. 14)
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 9, p. 15

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

namespace OnlineSelfishLB

/-- **Lemma 9** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3, Lemma 9,
p. 15). The fractional solution `X` returned by Algorithm 1 is speed-size-feasible.

There is one constant `c > 0` such that on every instance (`m ≥ 1` machines with positive speeds,
any number of jobs with positive sizes) Algorithm 1's fractional allocation is speed-size-feasible
with constant `c` for the makespan `OPT`.

**Formalization Note.** "c is a constant" (Definition 3) is one absolute `c`, chosen before the
instance. The speeds in Definition 3 are the true speeds, which Algorithm 1 receives as reports
(competitive analysis assumes truthful reports, p. 14). -/
theorem lemma_9 :
    ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ),
      (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        SpeedSizeFeasible c s p (alg1X s p) (optMakespan s p) := by sorry

end OnlineSelfishLB
