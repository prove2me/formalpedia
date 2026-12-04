-- Prove2me | Theorems.hex_e9.hex_92.Thm_PositivityTheory_SiegelWeilFormula_Khead_diff_cont_of_reg
-- name    : PositivityTheory.SiegelWeilFormula.Khead.diff_cont_of_reg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:06:10.282709+00:00
-- url     : https://prove2.me/theorems/e992f7f3-5fef-5e98-8a67-1500d096e928
-- title:
--   Khead: diff cont of reg
-- statement:
--   The Khead construction uses the diff cont of reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/EisensteinMeromorphy/DiffContOfReg.lean#L171-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/EisensteinMeromorphy/DiffContOfReg.lean#L171-L177

import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_2b.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_DiffContOfReg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Set GlobalTheory.Cont GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Khead
variable {X : Type} [TopologicalSpace X] {h : X → ℝ}

theorem PositivityTheory.SiegelWeilFormula.Khead.diff_cont_of_reg {G : ℂ → X → ℂ} {U : Set ℂ} (hU : ∀ s ∈ U, An.Reg h G s) :
    (∀ x, DifferentiableOn ℂ (G · x) U) ∧ ContinuousOn (fun y : ℂ × X => G y.1 y.2) (U ×ˢ univ) := by sorry
