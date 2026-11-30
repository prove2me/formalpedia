-- Prove2me | Theorems.hex_e0.hex_0f.Thm_GlobalTheory_SimMult_exists_norm_finset
-- name    : GlobalTheory.SimMult.exists_norm_finset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T20:12:50.825478+00:00
-- url     : https://prove2.me/theorems/e00ff87b-9dab-41a8-bb9b-02ecd2011950
-- title:
--   Sim Mult: exists norm finset
-- statement:
--   The Sim Mult construction uses the exists norm finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSimTrivialOfMult.lean#L137-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSimTrivialOfMult.lean#L137-L169

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SimMult
variable {O : Type*} [CommRing O] (σ : O →+* O)

theorem GlobalTheory.SimMult.exists_norm_finset (hσ : ∀ x, σ (σ x) = x) (ν : ℤ) (S : Set (Ideal O)) (hS : S.Finite)
    (hmax : ∀ P ∈ S, P.IsMaximal) (hloc : ∀ P ∈ S, ∃ c, c * σ c - ν ∈ P) :
    ∃ c, ∀ P ∈ S, c * σ c - ν ∈ P := by sorry
