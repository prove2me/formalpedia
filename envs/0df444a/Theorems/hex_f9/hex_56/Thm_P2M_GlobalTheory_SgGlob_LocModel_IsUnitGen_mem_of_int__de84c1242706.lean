-- Prove2me | Theorems.hex_f9.hex_56.Thm_P2M_GlobalTheory_SgGlob_LocModel_IsUnitGen_mem_of_int__de84c1242706
-- name    : P2M_GlobalTheory_SgGlob_LocModel_IsUnitGen_mem_of_int__de84c1242706
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:25:16.717414+00:00
-- url     : https://prove2.me/theorems/f956f36c-66c5-5002-aca1-53e69d5f6c6f
-- title:
--   P2 M Global Theory Sg Glob Loc Model Is Unit Gen mem of int  de84c1242706: P2 M Global Theory Sg Glob Loc Model Is Unit Gen mem of int  de84c1242706
-- statement:
--   The P2 M Global Theory Sg Glob Loc Model Is Unit Gen mem of int  de84c1242706 construction uses the P2 M Global Theory Sg Glob Loc Model Is Unit Gen mem of int  de84c1242706 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L39-L40

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
open GlobalTheory.SgGlob.LocModel.IsUnitGen
variable {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n)
include h

theorem P2M_GlobalTheory_SgGlob_LocModel_IsUnitGen_mem_of_int__de84c1242706 {a : K} (ha : IsIntegral 𝒪[K] (algebraMap K B a)) : a ∈ 𝒪[K] := by sorry

alias «GlobalTheory».«SgGlob».«LocModel».«IsUnitGen».«mem_of_int'» := P2M_GlobalTheory_SgGlob_LocModel_IsUnitGen_mem_of_int__de84c1242706
