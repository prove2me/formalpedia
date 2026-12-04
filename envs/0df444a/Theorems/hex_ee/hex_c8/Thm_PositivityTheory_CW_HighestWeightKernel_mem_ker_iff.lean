-- Prove2me | Theorems.hex_ee.hex_c8.Thm_PositivityTheory_CW_HighestWeightKernel_mem_ker_iff
-- name    : PositivityTheory.CW.HighestWeightKernel.mem_ker_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:09.680834+00:00
-- url     : https://prove2.me/theorems/eec88b29-ff8f-509a-953f-e9a37e781a11
-- title:
--   Highest Weight Kernel: mem ker iff
-- statement:
--   The Highest Weight Kernel construction uses the mem ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KTypesFiniteOfHighestWeight.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KTypesFiniteOfHighestWeight.lean#L58-L60

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_1e.hex_5a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_KTypesFiniteOfHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary IsKHWVec IsKStableSub adjSign)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.HighestWeightKernel
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.CW.HighestWeightKernel.mem_ker_iff (μ : ℝ) (x : V) :
    x ∈ LinearMap.ker (casimirK ε E - (μ : ℂ) • (1 : Module.End ℂ V)) ↔ casimirK ε E x = (μ : ℂ) • x := by sorry
