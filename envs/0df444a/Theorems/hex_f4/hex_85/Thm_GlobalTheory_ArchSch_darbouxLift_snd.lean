-- Prove2me | Theorems.hex_f4.hex_85.Thm_GlobalTheory_ArchSch_darbouxLift_snd
-- name    : GlobalTheory.ArchSch.darbouxLift_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:20:55.688592+00:00
-- url     : https://prove2.me/theorems/f4853a08-3033-5278-8901-7fbdf34464e1
-- title:
--   Arch Sch: darboux Lift snd
-- statement:
--   The Arch Sch construction uses the darboux Lift snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxLiftMulEqZero.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxLiftMulEqZero.lean#L15-L16

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxLiftMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.ArchSch

theorem GlobalTheory.ArchSch.darbouxLift_snd (F : Type) [Field F] [NumberField F] (ξ : mixedEmbedding.mixedSpace F) :
    (liftA F ξ).2 = 0 := by sorry
