-- Prove2me | Theorems.hex_f4.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_normal_model
-- name    : GlobalTheory.CompanionTheory.Ar.HtJoin.exists_normal_model
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:32:31.045009+00:00
-- url     : https://prove2.me/theorems/f470a880-4626-44a7-be3d-e875ba8eca31
-- title:
--   Ht Join: exists normal model
-- statement:
--   The Ht Join construction uses the exists normal model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L224-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L224-L295

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {Ω₁ Ω₂ Ω : Type} [Field Ω₁] [Field Ω₂] [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.HtJoin.exists_normal_model {κ₁ κ₂ : Type} [Finite κ₁] [Finite κ₂] (i₁ : Ω₁ →+* Ω) (i₂ : Ω₂ →+* Ω) (x₁ : κ₁ → Ω₁)
    (x₂ : κ₂ → Ω₂) {X₁ X₂ : Scheme.{0}} {ξ₁ : Spec (CommRingCat.of Ω₁) ⟶ X₁} {ξ₂ : Spec (CommRingCat.of Ω₂) ⟶ X₂}
    (hfin : letI := i₁.toAlgebra; Module.Finite Ω₁ Ω) (t₁ : CoordTie ℤ ξ₁ x₁) (t₂ : CoordTie ℤ ξ₂ x₂) :
    ∃ (κ' : Type) (_ : Finite κ') (y' : κ' → Ω) (M' : PModel ℤ y'), Flat.NormalCpt M'.ξ ∧
      (∀ p : Cpt M'.ξ, ∃ d, InChart M'.ξ (fun j => i₁ (x₁ j)) d p) ∧
      (∀ p : Cpt M'.ξ, ∃ d, InChart M'.ξ (fun j => i₂ (x₂ j)) d p) := by sorry
