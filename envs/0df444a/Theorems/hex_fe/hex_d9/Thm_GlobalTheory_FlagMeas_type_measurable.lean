-- Prove2me | Theorems.hex_fe.hex_d9.Thm_GlobalTheory_FlagMeas_type_measurable
-- name    : GlobalTheory.FlagMeas.type_measurable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:49:51.672433+00:00
-- url     : https://prove2.me/theorems/fed971ed-0454-5615-87cc-01aef2412a06
-- title:
--   Flag Meas: type measurable
-- statement:
--   The Flag Meas construction uses the type measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L479-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHasFlag.lean#L479-L582

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas

theorem GlobalTheory.FlagMeas.type_measurable : ∀ (I : AutInst) (a : ℕ) (j : Fin a → ℕ), ∃ s : I.GA → Fin a → ℝ, Measurable s ∧
    MeasurableSet {x : I.GA | ∃ τ, HasType I x j τ} ∧ ∀ x τ, HasType I x j τ → s x = τ := by sorry
