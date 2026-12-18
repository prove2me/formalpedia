-- Prove2me | Theorems.hex_f1.hex_60.Thm_PersuadeLearn_lemma_5
-- name    : PersuadeLearn.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:01:23.711793+00:00
-- url     : https://prove2.me/theorems/f1604cc4-291a-593f-b7b3-562c64fc1e23
-- title:
--   Lemma 5 — existence and uniqueness of the interval rule of each mass
-- statement:
--   Let $\mu$ be a positive finite measure on $[0,1]$ with $\int x\,d\mu\le l|\mu|$ and let $\alpha=g(\mu)$ be the mass of its greedy measure. For every $0<\beta\le\alpha$ there is exactly one interval measure $\nu$ of $\mu$ with $|\nu|=\beta$.
--
--   Differences from the source:
--   - generalization: probability measure μ_1 with mean π < l → every positive finite μ with ∫x dμ ≤ l|μ|; reason: the proof of Theorem 1 applies it to the remaining masses μ_t, whose mean is below l; for μ̄ > l the claim fails at β = |μ| (no interval measure has mass |μ|)
--   - encoding: almost surely unique interval stopping rule with P(τ = 1) = β → unique interval measure ν (the stopped measure) of mass β; reason: a.s. uniqueness of the rule is uniqueness of the measure it stops
--   - encoding: g(μ) := |ν| for the greedy measure ν of μ (p. 26) → g(μ) := sup{|λ| : λ ≤ μ, ∫x dλ ≥ l·|λ|}; reason: the greedy measure has maximal mass among feasible sub-measures (p. 12), so the two agree for every finite μ
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 5, p. 13 (PDF 13); proof p. 34

import Mathlib
import Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 5 (arXiv:2407.13964v1, Lemma 5, p. 13 (PDF 13); proof p. 34). Let `α = g(μ)` be the
persuasion probability of the greedy policy with respect to `μ`. For any `0 < β ≤ α` there
exists an (almost surely) unique interval stopping rule `τ` with `P(τ = 1) = β`: the interval
measure of mass `β` exists and is unique.

**Formalization Note.** Stated for every positive finite measure `μ` with `∫ x dμ ≤ l |μ|`
instead of the probability `μ_1` with mean `π < l` (the proof of Theorem 1 applies the lemma to
the remaining masses `μ_t`, whose mean is below `l`). "Almost surely unique" is uniqueness of
the stopped measure `ν = P(τ = 1) P_{X_1}[· | τ = 1]`. -/
theorem lemma_5 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ : Measure Belief) [IsFiniteMeasure μ]
    (hμ : firstMoment μ ≤ l * mass μ) (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ greedyMass l μ) :
    ∃! ν : Measure Belief, IsIntervalMeasure l μ ν ∧ mass ν = β := by sorry

end PersuadeLearn
