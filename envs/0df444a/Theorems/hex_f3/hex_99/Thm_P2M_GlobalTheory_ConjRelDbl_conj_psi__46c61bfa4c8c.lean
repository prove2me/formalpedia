-- Prove2me | Theorems.hex_f3.hex_99.Thm_P2M_GlobalTheory_ConjRelDbl_conj_psi__46c61bfa4c8c
-- name    : P2M_GlobalTheory_ConjRelDbl_conj_psi__46c61bfa4c8c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:34:21.872652+00:00
-- url     : https://prove2.me/theorems/f39973d4-1cca-5a4c-9901-d5b2e14a6ce8
-- title:
--   P2 M Global Theory Conj Rel Dbl conj psi  46c61bfa4c8c: P2 M Global Theory Conj Rel Dbl conj psi  46c61bfa4c8c
-- statement:
--   The P2 M Global Theory Conj Rel Dbl conj psi  46c61bfa4c8c construction uses the P2 M Global Theory Conj Rel Dbl conj psi  46c61bfa4c8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGaussian.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGaussian.lean#L61-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverseStatement
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactorStatement
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctionalStatement
import Definitions.hex_39.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGaussian
import Theorems.hex_5c.hex_f2.Thm_GlobalTheory_DblEval_conjLin_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConjRelDbl
open GlobalTheory.DblEval (conjLin conjLin_apply)
variable {R : Type} [CommRing R] [Invertible (2 : R)]
variable (ψ : AddChar R ℂ) (hψ : ∀ t, ‖ψ t‖ = 1)
include hψ

theorem P2M_GlobalTheory_ConjRelDbl_conj_psi__46c61bfa4c8c (t : R) : starRingEnd ℂ (ψ t) = ψ⁻¹ t := by sorry

alias «GlobalTheory».«ConjRelDbl».«conj_psi'» := P2M_GlobalTheory_ConjRelDbl_conj_psi__46c61bfa4c8c
