-- Prove2me | Theorems.hex_df.hex_09.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_mul_diff
-- name    : PositivityTheory.Rg.Sw.AbsSt.tsb_mul_diff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:59:28.454137+00:00
-- url     : https://prove2.me/theorems/df09dc1c-5a91-5694-8b34-cd37578acf09
-- title:
--   Abs St: tsb mul diff
-- statement:
--   The Abs St construction uses the tsb mul diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L172-L175

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw

theorem PositivityTheory.Rg.Sw.AbsSt.tsb_mul_diff {n : ℕ} (X : Fin n → ℝ) (M : M2 n) (i j : Fin n ⊕ Fin n) :
    Differentiable ℂ (fun z => (M * aZ X z) i j) := by sorry
