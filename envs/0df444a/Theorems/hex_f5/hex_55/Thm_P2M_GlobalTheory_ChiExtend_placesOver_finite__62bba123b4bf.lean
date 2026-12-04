-- Prove2me | Theorems.hex_f5.hex_55.Thm_P2M_GlobalTheory_ChiExtend_placesOver_finite__62bba123b4bf
-- name    : P2M_GlobalTheory_ChiExtend_placesOver_finite__62bba123b4bf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:30.394146+00:00
-- url     : https://prove2.me/theorems/f555ebef-2f7d-573c-bc97-8f57f8fa14b1
-- title:
--   P2 M Global Theory Chi Extend places Over finite  62bba123b4bf: P2 M Global Theory Chi Extend places Over finite  62bba123b4bf
-- statement:
--   The P2 M Global Theory Chi Extend places Over finite  62bba123b4bf construction uses the P2 M Global Theory Chi Extend places Over finite  62bba123b4bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenCharacter.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenCharacter.lean#L12-L20

import Mathlib
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_7f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.ChiExtend

theorem P2M_GlobalTheory_ChiExtend_placesOver_finite__62bba123b4bf (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p ≠ 0) :
    (placesOver E p).Finite := by sorry

alias «GlobalTheory».«ChiExtend».«placesOver_finite'» := P2M_GlobalTheory_ChiExtend_placesOver_finite__62bba123b4bf
