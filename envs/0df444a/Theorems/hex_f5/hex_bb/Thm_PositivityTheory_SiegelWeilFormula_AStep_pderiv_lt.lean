-- Prove2me | Theorems.hex_f5.hex_bb.Thm_PositivityTheory_SiegelWeilFormula_AStep_pderiv_lt
-- name    : PositivityTheory.SiegelWeilFormula.AStep.pderiv_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:41:20.379169+00:00
-- url     : https://prove2.me/theorems/f5bbe7ef-57bf-454c-91d9-4f0de8e0c24e
-- title:
--   AStep: pderiv lt
-- statement:
--   The AStep construction uses the pderiv lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L59-L63

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep

theorem PositivityTheory.SiegelWeilFormula.AStep.pderiv_lt (p : Polynomial ℂ) (s₀ : ℂ) (j : ℕ) (hj : j < p.rootMultiplicity s₀) :
    iteratedDeriv j (fun z => p.eval z) s₀ = 0 := by sorry
