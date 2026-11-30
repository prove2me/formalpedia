-- Prove2me | Theorems.hex_eb.hex_91.Thm_LateralTheory_E_LeafKunEmptyPf_H_sub
-- name    : LateralTheory.E.LeafKunEmptyPf.H_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:47.291242+00:00
-- url     : https://prove2.me/theorems/eb9155af-6027-5adb-9b9e-e8839e26547a
-- title:
--   Leaf Kun Empty Pf: H sub
-- statement:
--   The Leaf Kun Empty Pf construction uses the H sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunEmptyPf.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunEmptyPf.lean#L43-L51

import Definitions.hex_0f.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafKunEmptyPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafKunEmptyPf.H_sub (Z : Scheme.{0}) [IsEmpty Z] (F : Shv R) (n : ℤ) : Subsingleton (H R (sch.obj Z) F n) := by sorry
