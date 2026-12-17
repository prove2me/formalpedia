-- Prove2me | Theorems.hex_de.hex_87.Thm_MainStatements_Tam_Plug_supremum_constant_log_bound_alt
-- name    : MainStatements.Tam.Plug.supremum_constant_log_bound_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:24.56427+00:00
-- url     : https://prove2.me/theorems/de8716e9-3647-524f-98c4-003e74082366
-- title:
--   Plug: supremum constant log bound alt
-- statement:
--   The Plug construction uses the supremum constant log bound alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/ConstantSupremum/SupremumConstantLogBound.lean#L28-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/ConstantSupremum/SupremumConstantLogBound.lean#L28-L96

import Definitions.hex_a9.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ConstantSupremum_Imports
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBound
import Definitions.hex_76.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFundamentalDomainVolumeLeStatement
import Definitions.hex_4d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainVolumeLowerStatement
import Definitions.hex_9a.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ConstantSupremum_SupremumConstantLogBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.Plug
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped ENNReal
open ReciprocityTheory.L2DbarEstimates GlobalTheory.SupConstSize Real

theorem MainStatements.Tam.Plug.supremum_constant_log_bound_alt : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r d M : ℕ) (w L : ℝ), 2 ≤ r → 1 ≤ d → 1 ≤ M → 1 ≤ L → 1 ≤ w → Real.log (fdeg E * r) ≤ L → Real.log M ≤ 30 * L → Real.log (dE E) ≤ 4 * fdeg E * L → Real.log d ≤ 4 * L → Real.log w ≤ 2 * L → 1 ≤ supConst2 E r d M w ∧ Real.log (supConst2 E r d M w) ≤ 250 * (fdeg E : ℝ) ^ 2 * (r : ℝ) ^ 2 * L := by sorry
