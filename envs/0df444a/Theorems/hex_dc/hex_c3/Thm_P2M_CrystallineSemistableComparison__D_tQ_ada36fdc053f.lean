-- Prove2me | Theorems.hex_dc.hex_c3.Thm_P2M_CrystallineSemistableComparison__D_tQ_ada36fdc053f
-- name    : P2M_CrystallineSemistableComparison__D_tQ_ada36fdc053f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:59.482379+00:00
-- url     : https://prove2.me/theorems/dcc3ebba-bb36-57b7-a2b7-cc8020ef7aa8
-- title:
--   P2 M Crystalline Semistable Comparison  D t Q ada36fdc053f: P2 M Crystalline Semistable Comparison  D t Q ada36fdc053f
-- statement:
--   The P2 M Crystalline Semistable Comparison  D t Q ada36fdc053f construction uses the P2 M Crystalline Semistable Comparison  D t Q ada36fdc053f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/IsUOfIsUnit.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/IsUOfIsUnit.lean#L41-L43

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Theorems.hex_e4.hex_ff.Thm_P2M_DeRhamTwist_Twist__D_tQ_18fbee196a1b
import Theorems.hex_07.hex_7e.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem P2M_CrystallineSemistableComparison__D_tQ_ada36fdc053f (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) : σD g (tQ l) = qQ l (period_ring_base.χ g) * tQ l := by sorry

alias «CrystallineSemistableComparison».«σD_tQ» := P2M_CrystallineSemistableComparison__D_tQ_ada36fdc053f
