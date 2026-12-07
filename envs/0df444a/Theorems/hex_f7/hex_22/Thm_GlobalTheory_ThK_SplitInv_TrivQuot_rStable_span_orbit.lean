-- Prove2me | Theorems.hex_f7.hex_22.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rStable_span_orbit
-- name    : GlobalTheory.ThK.SplitInv.TrivQuot.rStable_span_orbit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:11:00.387728+00:00
-- url     : https://prove2.me/theorems/f7227988-e867-5902-a44b-86720aba02ee
-- title:
--   Triv Quot: r Stable span orbit
-- statement:
--   The Triv Quot construction uses the r Stable span orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L23-L29

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]

theorem GlobalTheory.ThK.SplitInv.TrivQuot.rStable_span_orbit (G₀ : Subgroup H) (a : H → ℂ) :
    RStable G₀ (Submodule.span ℂ {ψ | ∃ g ∈ G₀, ψ = rt g a}) := by sorry
