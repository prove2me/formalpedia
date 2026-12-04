-- Prove2me | Theorems.hex_ef.hex_3a.Thm_PositivityTheory_ThKF0_Grow_nsq_smul
-- name    : PositivityTheory.ThKF0.Grow.nsq_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:48:44.596428+00:00
-- url     : https://prove2.me/theorems/ef3abbd4-42d3-58f1-8435-0c35ab7ab3b7
-- title:
--   Grow: nsq smul
-- statement:
--   The Grow construction uses the nsq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L85-L89

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [Fintype κ]

theorem PositivityTheory.ThKF0.Grow.nsq_smul (μ : @Measure (κ → AF F) (borel _)) (c : ℂ) (Φ : (κ → AF F) → ℂ) :
    nsq μ (c • Φ) = ‖c‖ₑ ^ 2 * nsq μ Φ := by sorry
