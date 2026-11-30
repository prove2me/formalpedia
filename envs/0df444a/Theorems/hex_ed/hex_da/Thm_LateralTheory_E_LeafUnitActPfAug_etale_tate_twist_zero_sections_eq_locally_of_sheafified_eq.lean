-- Prove2me | Theorems.hex_ed.hex_da.Thm_LateralTheory_E_LeafUnitActPfAug_etale_tate_twist_zero_sections_eq_locally_of_sheafified_eq
-- name    : LateralTheory.E.LeafUnitActPfAug.etale_tate_twist_zero_sections_eq_locally_of_sheafified_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:57:33.404399+00:00
-- url     : https://prove2.me/theorems/eddafc49-0a36-4806-bd84-5012fe44690a
-- title:
--   Leaf Unit Act Pf Aug: etale tate twist zero sections eq locally of sheafified eq
-- statement:
--   The Leaf Unit Act Pf Aug construction uses the etale tate twist zero sections eq locally of sheafified eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPfAug.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPfAug.lean#L46-L50

import Definitions.hex_1c.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPf
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitActPfAug
open LateralTheory.E.CupProductRingLaws

theorem LateralTheory.E.LeafUnitActPfAug.etale_tate_twist_zero_sections_eq_locally_of_sheafified_eq (q : ℕ) {U : Scheme.{0}} (x y : (twF q 0).obj Γ(U, ⊤))
    (h : ofRings.sec (twF q 0) U x = ofRings.sec (twF q 0) U y) :
    Loc U (fun V g => ((twF q 0).map g.appTop).hom x = ((twF q 0).map g.appTop).hom y) := by sorry
