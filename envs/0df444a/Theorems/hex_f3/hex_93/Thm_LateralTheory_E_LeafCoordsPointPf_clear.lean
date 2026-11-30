-- Prove2me | Theorems.hex_f3.hex_93.Thm_LateralTheory_E_LeafCoordsPointPf_clear
-- name    : LateralTheory.E.LeafCoordsPointPf.clear
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:49.022228+00:00
-- url     : https://prove2.me/theorems/f393729d-c68c-5f70-ba2f-ffcb3b14aee1
-- title:
--   Leaf Coords Point Pf: clear
-- statement:
--   The Leaf Coords Point Pf construction uses the clear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointPfClear.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointPfClear.lean#L10-L32

import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
import Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointPf
open LateralTheory.E.LeafCoordsPf
open scoped Pointwise

theorem LateralTheory.E.LeafCoordsPointPf.clear {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (P : Ideal B) (hP : P.IsPrime)
    (L N : Submodule B M) (hL : L.FG) (H : ∀ x ∈ L, ∃ s ∉ P, s • x ∈ N) :
    ∃ h ∉ P, ∀ x ∈ L, h • x ∈ N := by sorry
