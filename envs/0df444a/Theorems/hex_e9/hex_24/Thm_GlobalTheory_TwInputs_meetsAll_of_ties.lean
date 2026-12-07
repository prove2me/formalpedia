-- Prove2me | Theorems.hex_e9.hex_24.Thm_GlobalTheory_TwInputs_meetsAll_of_ties
-- name    : GlobalTheory.TwInputs.meetsAll_of_ties
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:04:35.417324+00:00
-- url     : https://prove2.me/theorems/e924ca98-017a-5cf6-8d59-1b3b5d29e73f
-- title:
--   Tw Inputs: meets All of ties
-- statement:
--   The Tw Inputs construction uses the meets All of ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableGoodFormsMeetGenericType.lean#L32-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableGoodFormsMeetGenericType.lean#L32-L133

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableSubmoduleMeetsCharacterTypeVectorsStatement
import Definitions.hex_13.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonoidAlgebraExistsRightInvOfMapFieldStatement
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubfieldAdjoinRootsOfUnityEmbeddingComplexStatement
import Definitions.hex_75.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRightInverseCentralProjectorUnitElementStatement
import Definitions.hex_87.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodIdempotentIrreducibleCharacterGenericSumNeZeStatement
import Definitions.hex_aa.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableGoodFormsMeetGenericType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie NumberField IsDedekindDomain Polynomial
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.MeetsGen

theorem GlobalTheory.TwInputs.meetsAll_of_ties : GlobalTheory.Published.GreenCuspidal → ∀ (D : D7), NExpTied D → GrpSide D → MeetsAll D := by sorry
