-- Prove2me | Theorems.hex_ff.hex_89.Thm_CovariantLearning_lemma_29
-- name    : CovariantLearning.lemma_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:09.695389+00:00
-- url     : https://prove2.me/theorems/ff8988bc-5421-5701-948e-24de36a2021e
-- title:
--   Lemma 29 — Fano/geometric-Rényi condition for hard families in Choi trace distance: nξ ≥ log|Z| − h₂(η) − η log(|Z|−1)
-- statement:
--   **Lemma 29** (conditions of hard families of channels in Choi trace distance), arXiv:2609.39280v1, p. 82. Let `{Λ_z}_{z ∈ Z}` be a finite family of channels with `|Z| ≥ 2`, `Λ⋆` a reference channel with `J⋆ ≻ 0`, `ε, ξ > 0`, `min_{z ≠ z′} d_tr(ρ_z, ρ_{z′}) ≥ 3ε` and `D̂₂(Λ_z‖Λ⋆) ≤ ξ`. If an `n`-query protocol outputs a channel `Λ̂` with `Prob_z[d_tr(ρ_z, ρ_Λ̂) ≤ ε] ≥ 1 - η` for every `z`, `0 ≤ η ≤ 1/2`, then `n ξ ≥ log|Z| - h₂(η) - η log(|Z| - 1)`.
--
--   Differences from the source:
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - reading: a quantum circuit using n queries → an n-slot quantum comb with memory ℂ^r (r arbitrary) followed by a measurement, estimates reported by Choi operators and required to be channels; reason: the most general adaptive strategy; the paper's proof (Lemma 29) works with n-slot combs
--   - encoding: J_⋆ ≻ 0, D̂₂(Λ_z‖Λ_⋆) = log‖Tr_out(J_z J_⋆^{-1} J_z)‖_∞ → positive definite Choi matrix, matrix inverse, partial trace over the output factor, operator norm; reason: same objects
-- source:
--   arXiv:2609.39280v1, Lemma 29, p. 82

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 29** (conditions of hard families of channels in Choi trace distance),
arXiv:2609.39280v1, p. 82. Let `{Λ_z}_{z ∈ Z}` be a finite family of channels with `|Z| ≥ 2`, `Λ⋆` a
reference channel with `J⋆ ≻ 0`, `ε, ξ > 0`, `min_{z ≠ z′} d_tr(ρ_z, ρ_{z′}) ≥ 3ε` and
`D̂₂(Λ_z‖Λ⋆) ≤ ξ`. If an `n`-query protocol outputs a channel `Λ̂` with
`Prob_z[d_tr(ρ_z, ρ_Λ̂) ≤ ε] ≥ 1 - η` for every `z`, `0 ≤ η ≤ 1/2`, then
`n ξ ≥ log|Z| - h₂(η) - η log(|Z| - 1)`. -/
theorem lemma_29 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Z : Type} [Fintype Z] (hZ : 2 ≤ Fintype.card Z) (Λz : Z → LMap ι κ) (Λs : LMap ι κ)
    (hΛz : ∀ z, IsCPTP (Λz z)) (hΛs : IsCPTP Λs) (hJ : (choi Λs).PosDef) (ε ξ η : ℝ)
    (hε : 0 < ε) (hξ : 0 < ξ) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hsep : ∀ z z', z ≠ z' → 3 * ε ≤ choiDist (Λz z) (Λz z'))
    (hdiv : ∀ z, geoRenyi2 (Λz z) Λs ≤ ξ)
    (n r : ℕ) (S : SeqStrategy ι κ n r (Matrix (ι × κ) (ι × κ) ℂ))
    (hch : ∀ z, S.law (Λz z) {J | ¬ IsChoiOfChannel J} = 0)
    (hsucc : ∀ z, ENNReal.ofReal (1 - η) ≤ S.law (Λz z) {J | choiDist (Λz z) (choiToMap J) ≤ ε}) :
    Real.log (Fintype.card Z) - binEnt η - η * Real.log ((Fintype.card Z : ℝ) - 1) ≤ n * ξ := by sorry

end CovariantLearning
