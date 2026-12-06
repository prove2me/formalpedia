-- Prove2me | Theorems.hex_e5.hex_c8.Thm_PositivityTheory_ThKR_sympl_of_mem
-- name    : PositivityTheory.ThKR.sympl_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:15:25.864395+00:00
-- url     : https://prove2.me/theorems/e5c89d60-cb3a-54e0-8008-093afff03858
-- title:
--   Th KR: sympl of mem
-- statement:
--   The Th KR construction uses the sympl of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SymplOfMem.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SymplOfMem.lean#L21-L24

import Mathlib
import Definitions.hex_51.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieG
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Definitions.hex_d6.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_SymplOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKR
open Complex Matrix Filter Topology GlobalTheory.RealWeil PositivityTheory.RL PositivityTheory.RL.Up
variable {l : Type} [Fintype l] [DecidableEq l]

theorem PositivityTheory.ThKR.sympl_of_mem {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (h : A ∈ Matrix.symplecticGroup l ℝ) (w w' : l ⊕ l → ℝ) :
    sympl (A *ᵥ w) (A *ᵥ w') = sympl w w' := by sorry
