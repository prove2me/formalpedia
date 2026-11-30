-- Prove2me | Theorems.hex_dc.hex_2d.Thm_GlobalTheory_finite_projective_of_isLocallyConstant_finrank_range
-- name    : GlobalTheory.finite_projective_of_isLocallyConstant_finrank_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:35:31.677701+00:00
-- url     : https://prove2.me/theorems/dc2d3447-7839-53ff-be41-17a5c0fc80e4
-- title:
--   Global Theory: finite projective of is Locally Constant finrank range
-- statement:
--   The Global Theory construction uses the finite projective of is Locally Constant finrank range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L180-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L180-L218

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open Semicont
variable {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]
universe u v

theorem GlobalTheory.finite_projective_of_isLocallyConstant_finrank_range [IsReduced R]
    [Module.Finite R E] [Module.Projective R E] [Module.Finite R F] [Module.Projective R F]
    (φ : E →ₗ[R] F)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      (LinearMap.range (φ.baseChange p.asIdeal.ResidueField))) :
    (Module.Finite R (LinearMap.range φ) ∧ Module.Projective R (LinearMap.range φ)) ∧
    (Module.Finite R (LinearMap.ker φ) ∧ Module.Projective R (LinearMap.ker φ)) ∧
    (Module.Finite R (F ⧸ LinearMap.range φ) ∧ Module.Projective R (F ⧸ LinearMap.range φ)) ∧
    (∃ P : Submodule R E, IsCompl (LinearMap.ker φ) P) ∧
    (∃ Q : Submodule R F, IsCompl (LinearMap.range φ) Q) ∧
    (∀ p : PrimeSpectrum R, Module.rankAtStalk (LinearMap.range φ) p =
      finrank p.asIdeal.ResidueField (LinearMap.range (φ.baseChange p.asIdeal.ResidueField))) ∧
    (∀ p : PrimeSpectrum R, Module.rankAtStalk (LinearMap.ker φ) p =
      finrank p.asIdeal.ResidueField (LinearMap.ker (φ.baseChange p.asIdeal.ResidueField))) ∧
    (∀ (S : Type u) (N : Type v) [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
      [Module S N] [IsScalarTower R S N], Bijective (LinearMap.tensorKer S N φ) ∧
        Injective ((LinearMap.range φ).subtype.lTensor N)) ∧
    ∀ (S : Type u) [CommRing S] [Algebra R S],
      (LinearMap.ker φ).baseChange S = LinearMap.ker (φ.baseChange S) ∧
        Injective ((LinearMap.ker φ).subtype.baseChange S) := by sorry
