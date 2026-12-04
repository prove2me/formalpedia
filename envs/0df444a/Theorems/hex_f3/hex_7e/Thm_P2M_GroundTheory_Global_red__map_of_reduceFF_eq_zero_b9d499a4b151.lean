-- Prove2me | Theorems.hex_f3.hex_7e.Thm_P2M_GroundTheory_Global_red__map_of_reduceFF_eq_zero_b9d499a4b151
-- name    : P2M_GroundTheory_Global_red__map_of_reduceFF_eq_zero_b9d499a4b151
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:53:05.918167+00:00
-- url     : https://prove2.me/theorems/f37e42b4-69fd-59a7-b1b3-3d5c5898c0bf
-- title:
--   P2 M Ground Theory Global red  map of reduce FF eq zero b9d499a4b151: P2 M Ground Theory Global red  map of reduce FF eq zero b9d499a4b151
-- statement:
--   The P2 M Ground Theory Global red  map of reduce FF eq zero b9d499a4b151 construction uses the P2 M Ground Theory Global red  map of reduce FF eq zero b9d499a4b151 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionNonconstant.lean#L91-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionNonconstant.lean#L91-L122

import Mathlib
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Definitions.hex_4a.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddGeneric
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_1d.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonconstant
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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W')))]
variable [W.IsElliptic] [W'.IsElliptic]

theorem P2M_GroundTheory_Global_red__map_of_reduceFF_eq_zero_b9d499a4b151
    {R : ((W'.baseChange K).baseChange (W.baseChange K).toAffine.FunctionField).toAffine.Point}
    (hR : reduceFF K W W' R = 0) :
    red₂ K W W' W' (Point.map (IsScalarTower.toAlgHom K (W.baseChange K).toAffine.FunctionField
      (liftField₂ K W W')) R) = 0 := by sorry

alias «GroundTheory».«Global».«red₂_map_of_reduceFF_eq_zero» := P2M_GroundTheory_Global_red__map_of_reduceFF_eq_zero_b9d499a4b151
