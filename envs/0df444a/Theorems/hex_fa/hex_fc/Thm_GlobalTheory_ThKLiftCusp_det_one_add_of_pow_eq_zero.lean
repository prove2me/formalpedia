-- Prove2me | Theorems.hex_fa.hex_fc.Thm_GlobalTheory_ThKLiftCusp_det_one_add_of_pow_eq_zero
-- name    : GlobalTheory.ThKLiftCusp.det_one_add_of_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:36.005897+00:00
-- url     : https://prove2.me/theorems/fafca0ac-cba6-515d-822e-e337e6f7eaef
-- title:
--   Th KLift Cusp: det one add of pow eq zero
-- statement:
--   The Th KLift Cusp construction uses the det one add of pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDetEqOne.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDetEqOne.lean#L17-L29

import Mathlib
import Definitions.hex_d5.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCocompact_IsReducedInfiniteAdeleRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_43.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDetEqOne
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.Doubling
open GlobalTheory GlobalTheory.ThKLiftCusp

theorem GlobalTheory.ThKLiftCusp.det_one_add_of_pow_eq_zero {R : Type} [CommRing R] [IsReduced R] {n : Type} [Fintype n] [DecidableEq n]
    (N : Matrix n n R) (k : ℕ) (hN : N ^ k = 0) : (1 + N).det = 1 := by sorry
