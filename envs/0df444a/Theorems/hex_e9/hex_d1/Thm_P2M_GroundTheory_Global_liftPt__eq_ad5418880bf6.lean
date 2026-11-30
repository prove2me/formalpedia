-- Prove2me | Theorems.hex_e9.hex_d1.Thm_P2M_GroundTheory_Global_liftPt__eq_ad5418880bf6
-- name    : P2M_GroundTheory_Global_liftPt__eq_ad5418880bf6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:39.483554+00:00
-- url     : https://prove2.me/theorems/e9d17a86-8194-50ed-85ea-c4e16bb67e7f
-- title:
--   P2 M Ground Theory Global lift Pt  eq ad5418880bf6: P2 M Ground Theory Global lift Pt  eq ad5418880bf6
-- statement:
--   The P2 M Ground Theory Global lift Pt  eq ad5418880bf6 construction uses the P2 M Ground Theory Global lift Pt  eq ad5418880bf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L153-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L153-L169

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
variable [W.IsElliptic]

theorem P2M_GroundTheory_Global_liftPt__eq_ad5418880bf6 : ∃ h, liftPt₁ K W = Point.some
    (algebraMap (gaussRing (gaussCurve W W)) (liftField K W)
      (algebraMap (gaussRing W) _ (gaussX W)))
    (algebraMap (gaussRing (gaussCurve W W)) (liftField K W)
      (algebraMap (gaussRing W) _ (gaussY W))) h := by sorry

alias «GroundTheory».«Global».«liftPt₁_eq» := P2M_GroundTheory_Global_liftPt__eq_ad5418880bf6
