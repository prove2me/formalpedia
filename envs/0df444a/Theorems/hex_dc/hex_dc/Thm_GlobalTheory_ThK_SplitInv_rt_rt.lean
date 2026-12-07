-- Prove2me | Theorems.hex_dc.hex_dc.Thm_GlobalTheory_ThK_SplitInv_rt_rt
-- name    : GlobalTheory.ThK.SplitInv.rt_rt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:40:25.63231+00:00
-- url     : https://prove2.me/theorems/dcdcb749-3326-5b98-ab0d-e41cc70daf2f
-- title:
--   Split Inv: rt rt
-- statement:
--   The Split Inv construction uses the rt rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftMemLiftSpace.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftMemLiftSpace.lean#L19-L20

import Mathlib
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Theorems.hex_d2.hex_68.Thm_GlobalTheory_CuspRep_RankOne_rt_rt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv
variable {H : Type} [Group H]

theorem GlobalTheory.ThK.SplitInv.rt_rt (k k' : H) (φ : H → ℂ) : rt k (rt k' φ) = rt (k * k') φ := by sorry
