-- Prove2me | Theorems.hex_ff.hex_d0.Thm_GroundTheory_Arith_Abelian_weilPairing_homPt_homPt
-- name    : GroundTheory.Arith.Abelian.weilPairing_homPt_homPt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:38.294135+00:00
-- url     : https://prove2.me/theorems/ffd0b671-be77-5be6-bd01-63f8c5095c56
-- title:
--   Abelian: weil Pairing hom Pt hom Pt
-- statement:
--   The Abelian construction uses the weil Pairing hom Pt hom Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L100-L110

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable {ℓ}

theorem GroundTheory.Arith.Abelian.weilPairing_homPt_homPt {n : ℕ} (hn : (n : F) ≠ 0) (a : isogEnd E) {P Q : E.toAffine.Point}
    (hP : n • P = 0) (hQ : n • Q = 0) :
    weilPairing E n (homPt a P) (homPt a Q) = weilPairing E n P Q ^ (homDeg a).toNat := by sorry
