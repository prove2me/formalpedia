-- Prove2me | Theorems.hex_f8.hex_7b.Thm_LateralTheory_E_LeafNatCupPf_sub_pull
-- name    : LateralTheory.E.LeafNatCupPf.sub_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:09.126473+00:00
-- url     : https://prove2.me/theorems/f87b734d-11e6-5696-9966-55e5bc897ba7
-- title:
--   Leaf Nat Cup Pf: sub pull
-- statement:
--   The Leaf Nat Cup Pf construction uses the sub pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatCupPf.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatCupPf.lean#L42-L47

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_63.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatCupPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNatCupPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafNatCupPf.sub_pull {E E' : Spc} (f : E ⟶ E') {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) :
    (f.app (op (SimplexCategory.mk l))).app (op U) (x.sub j l h) =
      Sx.sub (E := E') (N := N) ((f.app (op (SimplexCategory.mk N))).app (op U) x) j l h := by sorry
