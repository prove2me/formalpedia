-- Prove2me | Definitions.hex_dd.hex_29.Def_CapacityGap_ProductOutputEnsembles
-- name    : CapacityGap_ProductOutputEnsembles
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:17:10.794603+00:00
-- url     : https://prove2.me/theorems/dd296613-5c3a-5544-9142-6e65c0447b47
-- title:
--   Independent ensembles of finite quantum channel outputs
-- statement:
--   Two independently chosen ensembles of channel outputs give an ensemble for the tensor product channel. Pair the output labels, multiply their probabilities, and take the tensor product of their density matrices. The construction also allows labels in an arbitrary finite type.
-- source:
--   https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/HolevoTensorSuperadditivity.lean#L126

import Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
import Definitions.hex_44.hex_8d.Def_Nonadditivity_HolevoTensorSuperadditivity
/-
Copyright (c) 2026 the Nonadditivity project contributors.
Adapted from Nonadditivity/HolevoTensorSuperadditivity.lean for the public finite-channel definitions.
-/
noncomputable section

namespace Nonadditivity

open Entropy Channels Channels.KrausChannel
open scoped BigOperators Kronecker Matrix

namespace StateEnsembles

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
/-- An ensemble with an arbitrary finite label type, represented in the defining
`Fin`-indexed collection without changing its weights or states. -/
def Ensemble.ofFinite {α : Type*} [Fintype α] {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) : Ensemble outputs where
  size := Fintype.card α
  weight := p ∘ (Fintype.equivFin α).symm
  weight_nonneg := fun a => hp ((Fintype.equivFin α).symm a)
  weight_sum := ((Fintype.equivFin α).symm.sum_comp p).trans hsum
  state := ρ ∘ (Fintype.equivFin α).symm
  state_mem := fun a => hρ ((Fintype.equivFin α).symm a)
theorem Ensemble.ofFinite_average {α : Type*} [Fintype α]
    {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) :
    (Ensemble.ofFinite p hp hsum ρ hρ).average = DensityMatrix.mixture p hp hsum ρ := by
  apply DensityMatrix.ext
  exact (Fintype.equivFin α).symm.sum_comp (fun a => (p a : ℂ) • (ρ a).matrix)
theorem Ensemble.ofFinite_information {α : Type*} [Fintype α]
    {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) :
    (Ensemble.ofFinite p hp hsum ρ hρ).information =
      (DensityMatrix.mixture p hp hsum ρ).vonNeumann - ∑ a, p a * (ρ a).vonNeumann := by
  unfold Ensemble.information
  rw [Ensemble.ofFinite_average]
  congr 1
  exact (Fintype.equivFin α).symm.sum_comp (fun a => p a * (ρ a).vonNeumann)
end StateEnsembles

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
/-- The independent product of two actual channel-output ensembles. -/
def productEnsemble (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    StateEnsembles.Ensemble (T.tensor S).outputs :=
  StateEnsembles.Ensemble.ofFinite (fun ab : Fin e.size × Fin f.size =>
    e.weight ab.1 * f.weight ab.2)
    (fun ab => mul_nonneg (e.weight_nonneg _) (f.weight_nonneg _))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum,
      e.weight_sum, f.weight_sum])
    (fun ab => (e.state ab.1).tensor (f.state ab.2))
    (fun ab => by
      obtain ⟨ρ, hρ⟩ := e.state_mem ab.1
      obtain ⟨σ, hσ⟩ := f.state_mem ab.2
      exact ⟨ρ.tensor σ, by rw [tensor_output, hρ, hσ]⟩)

end Channels.KrausChannel
end Nonadditivity


