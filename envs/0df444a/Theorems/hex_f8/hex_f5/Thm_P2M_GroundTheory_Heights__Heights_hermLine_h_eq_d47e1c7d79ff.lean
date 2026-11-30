-- Prove2me | Theorems.hex_f8.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_hermLine_h_eq_d47e1c7d79ff
-- name    : P2M_GroundTheory_Heights__Heights_hermLine_h_eq_d47e1c7d79ff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:43:35.772629+00:00
-- url     : https://prove2.me/theorems/f8f59113-8053-49be-8733-501b1b830114
-- title:
--   P2 M Ground Theory Heights  Heights herm Line h eq d47e1c7d79ff: P2 M Ground Theory Heights  Heights herm Line h eq d47e1c7d79ff
-- statement:
--   The P2 M Ground Theory Heights  Heights herm Line h eq d47e1c7d79ff construction uses the P2 M Ground Theory Heights  Heights herm Line h eq d47e1c7d79ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralChart.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralChart.lean#L14-L18

import Mathlib
import Definitions.hex_e5.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartArea
import Definitions.hex_06.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartIntegrable
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_60.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsSheet sheetDensity ptsIntegralAt pot)

theorem P2M_GroundTheory_Heights__Heights_hermLine_h_eq_d47e1c7d79ff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S)
    (z : (Σ _ : Unit, PBlk n ()) → ℂ) :
    (IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS).h z = ‖WithLp.toLp 2 (S *ᵥ fun i => z ⟨(), i⟩)‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«hermLine_h_eq» := P2M_GroundTheory_Heights__Heights_hermLine_h_eq_d47e1c7d79ff
