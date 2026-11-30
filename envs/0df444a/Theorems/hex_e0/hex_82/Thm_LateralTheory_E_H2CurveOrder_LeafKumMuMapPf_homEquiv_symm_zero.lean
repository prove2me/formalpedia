-- Prove2me | Theorems.hex_e0.hex_82.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_homEquiv_symm_zero
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.homEquiv_symm_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:32:22.883035+00:00
-- url     : https://prove2.me/theorems/e082e86c-040c-47c0-88d5-3e6453d1c74d
-- title:
--   Leaf Kum Mu Map Pf: hom Equiv symm zero
-- statement:
--   The Leaf Kum Mu Map Pf construction uses the hom Equiv symm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L167-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L167-L169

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

theorem LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.homEquiv_symm_zero {X : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))} {Y : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ)} :
    ((adjW q).homEquiv X Y).symm 0 = 0 := by sorry
