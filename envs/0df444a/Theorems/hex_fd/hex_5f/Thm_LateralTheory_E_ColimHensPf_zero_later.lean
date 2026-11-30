-- Prove2me | Theorems.hex_fd.hex_5f.Thm_LateralTheory_E_ColimHensPf_zero_later
-- name    : LateralTheory.E.ColimHensPf.zero_later
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:56:55.284386+00:00
-- url     : https://prove2.me/theorems/fd5f7a44-44ce-5a9d-b805-a879269223bb
-- title:
--   Colim Hens Pf: zero later
-- statement:
--   The Colim Hens Pf construction uses the zero later property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L61-L64

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
variable {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
  (β : (Functor.const J).obj (CommRingCat.of B) ⟶ D) {c : Cocone D}
variable (hc : IsColimit c)
include hc

theorem LateralTheory.E.ColimHensPf.zero_later {j : J} (x : D.obj j) (h : (c.ι.app j).hom x = 0) :
    ∃ (j' : J) (f : j ⟶ j'), (D.map f).hom x = 0 := by sorry
