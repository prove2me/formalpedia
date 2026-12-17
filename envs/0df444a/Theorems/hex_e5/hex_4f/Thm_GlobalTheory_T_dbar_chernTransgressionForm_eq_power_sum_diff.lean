-- Prove2me | Theorems.hex_e5.hex_4f.Thm_GlobalTheory_T_dbar_chernTransgressionForm_eq_power_sum_diff
-- name    : GlobalTheory.T.dbar_chernTransgressionForm_eq_power_sum_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:57:34.601911+00:00
-- url     : https://prove2.me/theorems/e54fc108-9e29-51d1-af51-b4a86126ada1
-- title:
--   T: dbar chern Transgression Form eq power sum diff
-- statement:
--   The T construction uses the dbar chern Transgression Form eq power sum diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarChernTransgressionFormEqPowerSumDiffStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarChernTransgressionFormEqPowerSumDiffStatement.lean#L11-L12

import Mathlib
import Definitions.hex_01.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarChernTransgressionFormEqPowerSumDiff
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_41.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarChernTransgressionFormEqPowerSumDiffStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dbar_chernTransgressionForm_eq_power_sum_diff : ∀ (n : ℕ) (r : Type) [Fintype r] [DecidableEq r] (G G' : V n → Matrix r r ℂ) (v : V n), MContDiffAt ∞ G v → IsUnit (G v).det → MContDiffAt ∞ G' v → IsUnit (G' v).det → ∀ k, dbarAt (fun x => transAt G G' x k) v = (powAt G v k : Alt n) - powAt G' v k := by sorry
