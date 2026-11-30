-- Prove2me | Theorems.hex_df.hex_15.Thm_P2M_GroundTheory_Global_liftPt__eq_f77e450c76a5
-- name    : P2M_GroundTheory_Global_liftPt__eq_f77e450c76a5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:27.151386+00:00
-- url     : https://prove2.me/theorems/df151bf5-cf0a-5fc8-ae28-8bd1ae25ab67
-- title:
--   P2 M Ground Theory Global lift Pt  eq f77e450c76a5: P2 M Ground Theory Global lift Pt  eq f77e450c76a5
-- statement:
--   The P2 M Ground Theory Global lift Pt  eq f77e450c76a5 construction uses the P2 M Ground Theory Global lift Pt  eq f77e450c76a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L171-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L171-L177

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

theorem P2M_GroundTheory_Global_liftPt__eq_f77e450c76a5 : ∃ h, liftPt₂ K W = Point.some
    (algebraMap (gaussRing (gaussCurve W W)) (liftField K W) (gaussX (gaussCurve W W)))
    (algebraMap (gaussRing (gaussCurve W W)) (liftField K W) (gaussY (gaussCurve W W))) h := by sorry

alias «GroundTheory».«Global».«liftPt₂_eq» := P2M_GroundTheory_Global_liftPt__eq_f77e450c76a5
