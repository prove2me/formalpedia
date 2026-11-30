-- Prove2me | Theorems.hex_f7.hex_20.Thm_LateralTheory_E_LeafUnitAWPf_sec_sub
-- name    : LateralTheory.E.LeafUnitAWPf.sec_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:06.781142+00:00
-- url     : https://prove2.me/theorems/f72050c2-9ce7-525c-8ccc-660c32ad5221
-- title:
--   Leaf Unit AWPf: sec sub
-- statement:
--   The Leaf Unit AWPf construction uses the sec sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitAWPf.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitAWPf.lean#L9-L16

import Definitions.hex_08.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRingUnitPf
import Definitions.hex_82.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitAWPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitAWPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafRingUnitPf

theorem LateralTheory.E.LeafUnitAWPf.sec_sub {R : Type} [CommRing R] (F : Shv R) (s : ℤ) (hs : s < 0) (U : Scheme.{0}) :
    Subsingleton (Sec ((res R F).X s) U) := by sorry
