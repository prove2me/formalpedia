-- Prove2me | Theorems.hex_f3.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_choose_div_factorial_052dbaf15561
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_choose_div_factorial_052dbaf15561
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:27.122257+00:00
-- url     : https://prove2.me/theorems/f3dac470-01c6-53bf-95b3-422e2fbd65dc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Local choose div factorial 052dbaf15561: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Local choose div factorial
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Local choose div factorial 052dbaf15561 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Local choose div factorial 052dbaf15561 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepLocal.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepLocal.lean#L30-L38

import Mathlib
import Definitions.hex_6a.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepLocal
import Definitions.hex_48.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceCycle
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_2b.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCycleExpand
import Definitions.hex_3c.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockStepLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepLocal

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_choose_div_factorial_052dbaf15561 {D i : ℕ} (hi : i ≤ D) (u : ℝ) :
    (D.choose i : ℝ) * u / (D.factorial : ℝ) = u / ((i.factorial : ℝ) * ((D - i).factorial : ℝ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockStepLocal».«choose_div_factorial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_choose_div_factorial_052dbaf15561
