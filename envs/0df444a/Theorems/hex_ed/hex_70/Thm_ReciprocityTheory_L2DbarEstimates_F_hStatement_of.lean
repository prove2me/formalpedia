-- Prove2me | Theorems.hex_ed.hex_70.Thm_ReciprocityTheory_L2DbarEstimates_F_hStatement_of
-- name    : ReciprocityTheory.L2DbarEstimates.F.hStatement_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T16:49:21.024841+00:00
-- url     : https://prove2.me/theorems/ed70bd82-1024-58b2-8e79-1a46f733f819
-- title:
--   F: h Statement of
-- statement:
--   The F construction uses the h Statement of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/HStatementOf.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/HStatementOf.lean#L27-L43

import Definitions.hex_a0.hex_c4.Def_ReciprocityTheory_L2DbarEstimates_Localization_SSmooth
import Definitions.hex_b6.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_Localization_MultAdj
import Definitions.hex_c2.hex_0b.Def_ReciprocityTheory_L2DbarEstimates_Localization_Cutoff
import Definitions.hex_aa.hex_a2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightRel
import Definitions.hex_da.hex_fa.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBack
import Definitions.hex_02.hex_2a.Def_ReciprocityTheory_L2DbarEstimates_Localization_Localize
import Definitions.hex_61.hex_22.Def_ReciprocityTheory_L2DbarEstimates_Localization_Extend
import Definitions.hex_1a.hex_35.Def_ReciprocityTheory_L2DbarEstimates_Localization_IntegrableFd
import Definitions.hex_9f.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartFlat
import Definitions.hex_3a.hex_ba.Def_ReciprocityTheory_L2DbarEstimates_Localization_Imports
import Definitions.hex_a1.hex_c6.Def_ReciprocityTheory_L2DbarEstimates_Localization_PrimZeroOfNonpos
import Definitions.hex_41.hex_9b.Def_ReciprocityTheory_L2DbarEstimates_Localization_DerivSmoothTransitionOfOneLt
import Definitions.hex_73.hex_75.Def_ReciprocityTheory_L2DbarEstimates_Localization_ShellCeilEq
import Definitions.hex_7a.hex_95.Def_ReciprocityTheory_L2DbarEstimates_Localization_LeviZCoordChart
import Definitions.hex_6c.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_Localization_Choice
import Definitions.hex_13.hex_06.Def_ReciprocityTheory_L2DbarEstimates_Localization_Primed
import Definitions.hex_60.hex_5f.Def_ReciprocityTheory_L2DbarEstimates_Localization_Closure
import Definitions.hex_bc.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_Localization_KPsiHasCompactSupport
import Definitions.hex_33.hex_cc.Def_ReciprocityTheory_L2DbarEstimates_Localization_SplitTest
import Definitions.hex_0d.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_Localization_Locality
import Definitions.hex_4b.hex_97.Def_ReciprocityTheory_L2DbarEstimates_Localization_TestIneq
import Definitions.hex_c8.hex_65.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_RegMDbEqZeroOfNotMem
import Definitions.hex_f8.hex_77.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_Hormander
import Definitions.hex_c7.hex_91.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_HStatementOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F

theorem ReciprocityTheory.L2DbarEstimates.F.hStatement_of (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (hAP : APStatement n M) (hTIbp : TStarIbpStatement n M) (hChain : ChainStatement n M)
    (hReg : C.RegStatement) (hGraph : B.GraphSt (V n) MeasureTheory.volume ℝ)
    (hSmooth : B.SmoothSt (V n) MeasureTheory.volume) (hSupp : B.SupportSt (V n) MeasureTheory.volume)
    (hStd : B.StdSt (V n) MeasureTheory.volume) : HStatement n M := by sorry
