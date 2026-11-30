-- Prove2me | Theorems.hex_e3.hex_67.Thm_LateralTheory_E_LeafMapFPPf_sq
-- name    : LateralTheory.E.LeafMapFPPf.sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:10:27.472558+00:00
-- url     : https://prove2.me/theorems/e36760a1-5d88-5bd1-80a9-d448ad31c85c
-- title:
--   Leaf Map FPPf: sq
-- statement:
--   The Leaf Map FPPf construction uses the sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMapFPPf.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMapFPPf.lean#L24-L29

import Definitions.hex_e9.hex_d7.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairFPPf
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_1e.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapFPPf
import Theorems.hex_6a.hex_cb.Thm_LateralTheory_E_LeafPairFPPf_toR_incl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafPairFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapFPPf
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem LateralTheory.E.LeafMapFPPf.sq {R S : Subalgebra k Ω} (h : R ≤ S) {C D : Scheme.{0}} {c : C ⟶ Sp Ω} {q : D ⟶ Sp R} {v : C ⟶ D}
    (hs : IsPullback v c q (toR R)) :
    IsPullback (pullback.lift v (c ≫ toR S) (by rw [Category.assoc, toR_incl, hs.w])) c
      (pullback.snd q (incl h)) (toR S) := by sorry
