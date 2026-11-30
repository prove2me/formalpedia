-- Prove2me | Theorems.hex_ec.hex_e8.Thm_GlobalTheory_SchurOrthOnSubgroup_schur_orthogonality
-- name    : GlobalTheory.SchurOrthOnSubgroup.schur_orthogonality
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:34.297684+00:00
-- url     : https://prove2.me/theorems/ece8d3ed-ee3c-4488-923b-227a23afd7e6
-- title:
--   Schur Orth On Subgroup: schur orthogonality
-- statement:
--   The Schur Orth On Subgroup construction uses the schur orthogonality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurOrthogonalitySubgroupMeasureOne.lean#L43-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurOrthogonalitySubgroupMeasureOne.lean#L43-L172

import Mathlib
import Definitions.hex_c5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalitySubgroupMeasureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SchurOrthOnSubgroup

theorem GlobalTheory.SchurOrthOnSubgroup.schur_orthogonality {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    (ν : Measure G) [ν.IsMulLeftInvariant] (Ω : Subgroup G) (hΩ : MeasurableSet (Ω : Set G))
    (hν : ν (Ω : Set G) = 1) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : G →* Module.End ℂ W)
    (hU : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hM : ∀ x y : W, Measurable fun g => ⟪x, ρ g y⟫_ℂ)
    (hirr : ∀ U : Submodule ℂ W, (∀ g ∈ Ω, U.map (ρ g) ≤ U) → U = ⊥ ∨ U = ⊤)
    (a a' x x' : W) :
    IntegrableOn (fun g => star ⟪a, ρ g⁻¹ x⟫_ℂ * ⟪a', ρ g⁻¹ x'⟫_ℂ) Ω ν ∧
      (Module.finrank ℂ W : ℂ) * ∫ g in (Ω : Set G), star ⟪a, ρ g⁻¹ x⟫_ℂ * ⟪a', ρ g⁻¹ x'⟫_ℂ ∂ν
        = ⟪a', a⟫_ℂ * ⟪x, x'⟫_ℂ := by sorry
