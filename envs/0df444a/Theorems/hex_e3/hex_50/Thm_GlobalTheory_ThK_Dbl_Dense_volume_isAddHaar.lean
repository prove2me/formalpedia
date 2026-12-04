-- Prove2me | Theorems.hex_e3.hex_50.Thm_GlobalTheory_ThK_Dbl_Dense_volume_isAddHaar
-- name    : GlobalTheory.ThK.Dbl.Dense.volume_isAddHaar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:28:35.678851+00:00
-- url     : https://prove2.me/theorems/e350ee5c-d5a3-5f31-bcdf-31ac441a062d
-- title:
--   Dense: volume is Add Haar
-- statement:
--   The Dense construction uses the volume is Add Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RealInvL.lean#L421-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RealInvL.lean#L421-L423

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {κ : Type} [Fintype κ]
variable {F : Type} [Field F] [NumberField F]
variable (F) (κ : Type)
open scoped Classical

theorem GlobalTheory.ThK.Dbl.Dense.volume_isAddHaar [Fintype κ] : (volume : Measure (κ → mixedEmbedding.mixedSpace F)).IsAddHaarMeasure := by sorry
