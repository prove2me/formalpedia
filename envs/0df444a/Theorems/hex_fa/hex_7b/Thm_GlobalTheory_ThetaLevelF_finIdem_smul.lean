-- Prove2me | Theorems.hex_fa.hex_7b.Thm_GlobalTheory_ThetaLevelF_finIdem_smul
-- name    : GlobalTheory.ThetaLevelF.finIdem_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:16:19.928992+00:00
-- url     : https://prove2.me/theorems/fa7bb4e0-a667-5861-8a30-0f9124c2a45e
-- title:
--   Theta Level F: fin Idem smul
-- statement:
--   The Theta Level F construction uses the fin Idem smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformAdelicSchwartzHasFiniteLevelCM.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformAdelicSchwartzHasFiniteLevelCM.lean#L36-L41

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransformStatement
import Definitions.hex_4d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformFixedBySmallFiniteHeisenberg
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilTransportAdelicSchwartzCmExtension
import Definitions.hex_02.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformAdelicSchwartzHasFiniteLevelCM
import Theorems.hex_35.hex_27.Thm_GlobalTheory_ThetaLevel_finIdem_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.ThetaLevelF
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThetaLevelF.finIdem_smul (z : AF F ⊗[F] E) (hz : infPartF F E z = 0) : pairA F 0 1 • z = z := by sorry
