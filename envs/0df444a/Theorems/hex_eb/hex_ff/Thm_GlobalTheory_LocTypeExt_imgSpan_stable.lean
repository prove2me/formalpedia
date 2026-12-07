-- Prove2me | Theorems.hex_eb.hex_ff.Thm_GlobalTheory_LocTypeExt_imgSpan_stable
-- name    : GlobalTheory.LocTypeExt.imgSpan_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:07:40.845391+00:00
-- url     : https://prove2.me/theorems/ebffcf61-c4e6-5119-9ed3-530d5394ff4f
-- title:
--   Loc Type Ext: img Span stable
-- statement:
--   The Loc Type Ext construction uses the img Span stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationRestrictionIntertwinerExists.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationRestrictionIntertwinerExists.lean#L46-L51

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_1a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionSubmoduleFunctionalInjectiveStatement
import Definitions.hex_98.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL GlobalTheory.LocTypeGood
open GlobalTheory GlobalTheory.LocTypeExt

theorem GlobalTheory.LocTypeExt.imgSpan_stable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (ρ : Representation ℂ G W) (g : G) : ∀ φ ∈ imgSpan π ρ, ρ g φ ∈ imgSpan π ρ := by sorry
