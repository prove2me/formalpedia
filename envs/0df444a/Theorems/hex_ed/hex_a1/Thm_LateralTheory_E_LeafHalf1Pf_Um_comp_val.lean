-- Prove2me | Theorems.hex_ed.hex_a1.Thm_LateralTheory_E_LeafHalf1Pf_Um_comp_val
-- name    : LateralTheory.E.LeafHalf1Pf.Um_comp_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:56:38.057547+00:00
-- url     : https://prove2.me/theorems/eda179d2-77e2-4aad-aad4-5be3e1c9f73c
-- title:
--   Leaf Half1 Pf: Um comp val
-- statement:
--   The Leaf Half1 Pf construction uses the Um comp val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L68-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L68-L68

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.Um_comp_val {N : ℕ} {A : Type} [CommRing A] {u v w : Um N A} (f : u ⟶ v) (g : v ⟶ w) : (f ≫ g).1 = g.1 * f.1 := by sorry
