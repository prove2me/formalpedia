-- Prove2me | Theorems.hex_e8.hex_ce.Thm_LateralTheory_E_LeafSHSysPf_poly_rep
-- name    : LateralTheory.E.LeafSHSysPf.poly_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:03.057556+00:00
-- url     : https://prove2.me/theorems/e8ceafca-16a7-5d99-bbbd-a380f9a37ac6
-- title:
--   Leaf SHSys Pf: poly rep
-- statement:
--   The Leaf SHSys Pf construction uses the poly rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L45-L57

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf
open Polynomial

theorem LateralTheory.E.LeafSHSysPf.poly_rep {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D)
    (hc : IsColimit c) (p : c.pt[X]) : ∃ (j : J) (P : (D.obj j)[X]), P.map (c.ι.app j).hom = p := by sorry
