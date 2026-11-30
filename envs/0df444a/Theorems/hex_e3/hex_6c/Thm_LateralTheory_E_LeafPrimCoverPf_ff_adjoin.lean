-- Prove2me | Theorems.hex_e3.hex_6c.Thm_LateralTheory_E_LeafPrimCoverPf_ff_adjoin
-- name    : LateralTheory.E.LeafPrimCoverPf.ff_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:17.373961+00:00
-- url     : https://prove2.me/theorems/e36ca029-2a17-566d-9534-36b1dfea24f5
-- title:
--   Leaf Prim Cover Pf: ff adjoin
-- statement:
--   The Leaf Prim Cover Pf construction uses the ff adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L41-L47

import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPrimCoverPf

theorem LateralTheory.E.LeafPrimCoverPf.ff_adjoin (A : Type) [CommRing A] [Nontrivial A] (q : ℕ) [NeZero q] :
    Module.FaithfullyFlat A (AdjoinRoot (cyclotomic q A)) := by sorry
