-- Prove2me | Theorems.hex_f4.hex_a1.Thm_LateralTheory_E_LeafSpreadVCut_succ_le_of_lt
-- name    : LateralTheory.E.LeafSpreadVCut.succ_le_of_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:40:14.387341+00:00
-- url     : https://prove2.me/theorems/f4a146b8-720a-56ed-8fc2-9d783a73e905
-- title:
--   Leaf Spread VCut: succ le of lt
-- statement:
--   The Leaf Spread VCut construction uses the succ le of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadVCut.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadVCut.lean#L41-L56

import Definitions.hex_61.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoVCut
import Definitions.hex_15.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadVCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadVCut

theorem LateralTheory.E.LeafSpreadVCut.succ_le_of_lt {a x : WithBot ℕ∞} (h : a < x) : a + 1 ≤ x ∧ a + 1 < ⊤ := by sorry
