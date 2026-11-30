-- Prove2me | Theorems.hex_e3.hex_11.Thm_LateralTheory_E_LeafEvMkPf_LeafEvMk_of
-- name    : LateralTheory.E.LeafEvMkPf.LeafEvMk_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:25.602962+00:00
-- url     : https://prove2.me/theorems/e311e22b-ef56-52aa-8d7a-5661e60716cf
-- title:
--   Leaf Ev Mk Pf: Leaf Ev Mk of
-- statement:
--   The Leaf Ev Mk Pf construction uses the Leaf Ev Mk of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafEvMkPf.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafEvMkPf.lean#L62-L70

import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Definitions.hex_db.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LeafEvMkPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafEvMkPf
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}

theorem LateralTheory.E.LeafEvMkPf.LeafEvMk_of : LateralTheory.E.ChernClassExistence.LeafEvMk := by sorry
