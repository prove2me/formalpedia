-- Prove2me | Theorems.hex_e6.hex_b6.Thm_PositivityTheory_ThKEst_FiniteAdelicSupportCompactness_isOpen_intAf
-- name    : PositivityTheory.ThKEst.FiniteAdelicSupportCompactness.isOpen_intAf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:06:07.810322+00:00
-- url     : https://prove2.me/theorems/e6b64636-eb02-5fcd-8147-9c5b8b8c3ac8
-- title:
--   Finite Adelic Support Compactness: is Open int Af
-- statement:
--   The Finite Adelic Support Compactness construction uses the is Open int Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IsCompactIntV.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IsCompactIntV.lean#L32-L35

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_e3.hex_65.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IsCompactIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.FiniteAdelicSupportCompactness
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKEst.FiniteAdelicSupportCompactness.isOpen_intAf : IsOpen {a : Af F | ∀ v, evalV F v a ∈ v.adicCompletionIntegers F} := by sorry
