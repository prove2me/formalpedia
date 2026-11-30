-- Prove2me | Theorems.hex_e9.hex_75.Thm_LateralTheory_E_LeafTwInjPf_aux
-- name    : LateralTheory.E.LeafTwInjPf.aux
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:22.07346+00:00
-- url     : https://prove2.me/theorems/e975bfcc-003d-577b-9ab2-4b55204754dd
-- title:
--   Leaf Tw Inj Pf: aux
-- statement:
--   The Leaf Tw Inj Pf construction uses the aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwInjPf.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwInjPf.lean#L70-L74

import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
import Definitions.hex_76.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafTwSecPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwInjPf

theorem LateralTheory.E.LeafTwInjPf.aux {q : ℕ} [NeZero q] {A : Type} [CommRing A] [Nontrivial A] (i : ℤ) (ζ : Prim q A)
    (x y : ULift.{1} (ZMod q))
    (h : x • (Submodule.Quotient.mk (p := twRel q i A) (Finsupp.single ζ (1 : ULift.{1} (ZMod q)))) =
      y • (Submodule.Quotient.mk (p := twRel q i A) (Finsupp.single ζ (1 : ULift.{1} (ZMod q))))) : x = y := by sorry
