-- Prove2me | Theorems.hex_f3.hex_db.Thm_Formalism_IndefR_Tow_SobPf_Chart_norm_le_sum
-- name    : Formalism.IndefR.Tow.SobPf.Chart.norm_le_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:17.44371+00:00
-- url     : https://prove2.me/theorems/f3dbdf77-24d7-58d3-b951-5b713b9bd83d
-- title:
--   Chart: norm le sum
-- statement:
--   The Chart construction uses the norm le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfChart.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfChart.lean#L17-L23

import Definitions.hex_c0.hex_61.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtOneProd
import Definitions.hex_ce.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped NNReal
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Chart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.Chart.norm_le_sum (X : Matrix (Fin n) (Fin n) ℂ) : ‖X‖ ≤ ∑ i, ∑ j, ‖X i j‖ := by sorry
