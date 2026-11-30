-- Prove2me | Theorems.hex_f8.hex_df.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_dbarAdjF_eq
-- name    : GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.dbarAdjF_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:33:34.398329+00:00
-- url     : https://prove2.me/theorems/f8df302f-4fe2-43af-bd78-732f62c0d63d
-- title:
--   Dbar Adj Sq: dbar Adj F eq
-- statement:
--   The Dbar Adj Sq construction uses the dbar Adj F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean#L55-L58

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq

theorem GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.dbarAdjF_eq {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (F : (Fin g → ℂ) → Ext (0 + 0 + g)) (z : Fin g → ℂ) :
    dbarAdjF G ψ F z = ∑ a, adjL G a (d10 F z (ev a) + d10 ψ z (ev a) • F z) := by sorry
