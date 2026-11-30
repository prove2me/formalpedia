-- Prove2me | Theorems.hex_ee.hex_39.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_aZ_entry
-- name    : PositivityTheory.Rg.Sw.AbsSt.tsb_aZ_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:30.377355+00:00
-- url     : https://prove2.me/theorems/ee39bf77-63f8-5d10-a4d8-0bfeca55992b
-- title:
--   Abs St: tsb a Z entry
-- statement:
--   The Abs St construction uses the tsb a Z entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L141-L147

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

theorem PositivityTheory.Rg.Sw.AbsSt.tsb_aZ_entry {n : ℕ} (X : Fin n → ℝ) (i j : Fin n ⊕ Fin n) :
    (∀ z, aZ X z i j = match i, j with
      | Sum.inl a, Sum.inl b => if a = b then Complex.exp (z * X a) else 0
      | Sum.inr a, Sum.inr b => if a = b then Complex.exp (-(z * X a)) else 0
      | _, _ => 0) := by sorry
