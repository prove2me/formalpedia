-- Prove2me | Theorems.hex_fc.hex_eb.Thm_CovariantLearning_corollary_14
-- name    : CovariantLearning.corollary_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:50.050032+00:00
-- url     : https://prove2.me/theorems/fceb60b4-81af-5820-950f-cf065913bbae
-- title:
--   Corollary 14 — lower bound n = Ω_d(k^{d⁴−1}/ε^{1/4}) for permutation-covariant channels in diamond distance
-- statement:
--   **Corollary 14** (lower bound for learning permutation-covariant channels in diamond distance), arXiv:2609.39280v1, p. 41. There is `ε₀ > 0` such that for every `d ≥ 2` there are `k₀(d)` and `c > 0` with: for `k ≥ k₀(d)`, `0 < ε ≤ ε₀`, every `n`-query learner with `Prob[d_⋄(Λ, Λ̂) ≤ ε] ≥ 2/3` for all `Λ ∈ PCovChan_{k,d}` has `n ≥ c k^{d⁴-1}/ε^{1/4}`.
--
--   Differences from the source:
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - reading: a quantum circuit using n queries → an n-slot quantum comb with memory ℂ^r (r arbitrary) followed by a measurement, estimates reported by Choi operators and required to be channels; reason: the most general adaptive strategy; the paper's proof (Lemma 29) works with n-slot combs
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - reading: there exist k₀(d) ∈ ℕ and ε₀ > 0 (fixed d) → ε₀ chosen before d (independent of d), k₀ and the Ω_d constant after d; reason: the stronger of the two readings; the proof takes ε₀ = ε₀(1/2) of Theorem 13, independent of d (declared in BRIEF.json)
-- source:
--   arXiv:2609.39280v1, Corollary 14, p. 41

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols
import Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Corollary 14** (lower bound for learning permutation-covariant channels in diamond distance),
arXiv:2609.39280v1, p. 41. There is `ε₀ > 0` such that for every `d ≥ 2` there are `k₀(d)` and
`c > 0` with: for `k ≥ k₀(d)`, `0 < ε ≤ ε₀`, every `n`-query learner with
`Prob[d_⋄(Λ, Λ̂) ≤ ε] ≥ 2/3` for all `Λ ∈ PCovChan_{k,d}` has `n ≥ c k^{d⁴-1}/ε^{1/4}`. -/
theorem corollary_14 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ d : ℕ, 2 ≤ d → ∃ (k₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ k : ℕ, k₀ ≤ k → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (n r : ℕ) (S : SeqStrategy (Fin k → Fin d) (Fin k → Fin d) n r
          (Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)),
        (∀ Λc ∈ PCovChan k d, S.law Λc {J | ¬ IsChoiOfChannel J} = 0) →
        (∀ Λc ∈ PCovChan k d,
          ENNReal.ofReal (2 / 3) ≤ S.law Λc {J | dDiamond Λc (choiToMap J) ≤ ε}) →
        c * (k : ℝ) ^ (d ^ 4 - 1) / ε ^ ((1 : ℝ) / 4) ≤ n := by sorry

end CovariantLearning
