-- Prove2me | Theorems.hex_ee.hex_f4.Thm_PayPersuade_proposition_3
-- name    : PayPersuade.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:46.555481+00:00
-- url     : https://prove2.me/theorems/eef4e2f9-71f3-5038-9f93-f9a8a4b67607
-- title:
--   Proposition 3 — after a positive transfer, later experiments put zero mass on E(k), at every optimum
-- statement:
--   In the i.i.d. model, suppose full information is strictly optimal for Receiver (Definition 5), and let σ be optimal. For every τ < ς, almost surely, a positive transfer in period τ implies that the experiment in period ς assigns probability zero to E(k): almost every induced posterior μ̂ lies outside E(k).
--
--   Differences from the source:
--   - encoding: the i.i.d. base model of §2 (no exogenous public signal) → an environment with signal space Unit and M̄(θ) = μ₀ for every θ; reason: with a one-point signal space the Bayes-rule version is forced to be the identity, so this is exactly the base model
--   - encoding: for every τ and Pσ-almost all hτ, for on-path recommendations (μ, a) and almost all on-path successors hς → for every pair τ < ς, almost surely along the trajectory law; reason: the nested almost-sure statements are equivalent by disintegration of the trajectory law; the quantifier over the countably many ς commutes with almost-surely
--   - reading: "t > 0 and μ̂ ∈ supp(ρ(hς)) ⟹ μ̂ ∈ E(k)ᶜ for almost all μ̂ and almost all hς ≻ (hτ, μ, a)" → ρ(hς)(E(k)) = 0 almost surely after a positive transfer; reason: "for almost all μ̂" makes the statement measure-theoretic: almost every posterior lies outside E(k)
--   - encoding: |supp μ| ≥ 2 → μ is not a point mass; reason: for a Borel probability measure on a compact metric space the support is a singleton exactly when μ is a Dirac mass
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Proposition 3, p. 18

import Definitions.hex_01.hex_6b.Def_PayPersuade_Uniform

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Proposition 3 (arXiv:2503.06007v6, p. 18). Suppose full information is strictly optimal for
Receiver. If `σ` is optimal then, for every `τ < ς`, almost surely, a positive transfer in period `τ`
is followed in period `ς` by an experiment that assigns probability zero to `E(k)`. -/
theorem proposition_3 {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀) (hFI : E.FullInfoStrictlyOptimal)
    (σ : Contract E μ₀) (hσ : Optimal σ) :
    ∀ τ ς : ℕ, τ < ς → ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey,
      0 < transferFlow σ τ x → σ.experiment ς (x.hist ς) (E.effectivenessRegion E.k) = 0 := by sorry

end PayPersuade
