-- Prove2me | Theorems.hex_f3.hex_74.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_kappa_pow
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.kappa_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:42.491803+00:00
-- url     : https://prove2.me/theorems/f3749c09-aa44-59ad-a2b7-9b7706b54c8d
-- title:
--   Leaf Kum Mu Map Pf: kappa pow
-- statement:
--   The Leaf Kum Mu Map Pf construction uses the kappa pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L175-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L175-L186

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
variable (q : ℕ) [NeZero q]

theorem LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.kappa_pow : kappa q ≫ LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powGm q = 0 := by sorry
