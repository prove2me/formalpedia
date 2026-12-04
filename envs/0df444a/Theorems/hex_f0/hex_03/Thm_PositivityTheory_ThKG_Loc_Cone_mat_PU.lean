-- Prove2me | Theorems.hex_f0.hex_03.Thm_PositivityTheory_ThKG_Loc_Cone_mat_PU
-- name    : PositivityTheory.ThKG.Loc.Cone.mat_PU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:47:00.355264+00:00
-- url     : https://prove2.me/theorems/f003fec6-781f-5394-a0e9-e4fbf3566725
-- title:
--   Cone: mat PU
-- statement:
--   The Cone construction uses the mat PU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ExtendByZeroOnSubsetApplyCoe.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ExtendByZeroOnSubsetApplyCoe.lean#L152-L153

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
variable {n : ℕ}

theorem PositivityTheory.ThKG.Loc.Cone.mat_PU {J : Matrix (Fin n) (Fin n) E} {a : AF F} (h : a * a = a) (g : UA σ J) :
    mat (PU σ J a g) = a • mat g + (1 - a) • (1 : Matrix _ _ (AE F E)) := by sorry
