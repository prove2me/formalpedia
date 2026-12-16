-- Prove2me | Theorems.hex_e1.hex_5b.Thm_GlobalTheory_ThK_ConeEulerFac_eInf_mul_eFin
-- name    : GlobalTheory.ThK.ConeEulerFac.eInf_mul_eFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:44:46.966563+00:00
-- url     : https://prove2.me/theorems/e15bc9ba-55cc-53c6-bc8f-1e901b5af9ff
-- title:
--   Cone Euler Fac: e Inf mul e Fin
-- statement:
--   The Cone Euler Fac construction uses the e Inf mul e Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalFactorDecomposition.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalFactorDecomposition.lean#L82-L85

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_25.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenStabilizerIntegral
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_01.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesSphericalVacuumVectorStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_6c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerComponentAtPlaceMemStatement
import Definitions.hex_6f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariantStatement
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorizationStatement
import Definitions.hex_a8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalFactorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEulerFac
open GlobalTheory.TruncFix (truncU)

theorem GlobalTheory.ThK.ConeEulerFac.eInf_mul_eFin {F : Type} [Field F] [NumberField F] (v : Pl F) : eInf F * eFin v = 0 := by sorry
