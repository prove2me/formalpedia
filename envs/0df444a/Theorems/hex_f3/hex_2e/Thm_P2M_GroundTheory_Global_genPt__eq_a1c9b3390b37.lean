-- Prove2me | Theorems.hex_f3.hex_2e.Thm_P2M_GroundTheory_Global_genPt__eq_a1c9b3390b37
-- name    : P2M_GroundTheory_Global_genPt__eq_a1c9b3390b37
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:53:04.92191+00:00
-- url     : https://prove2.me/theorems/f32efc81-bba1-5eb6-b5a9-5f93b18e0b14
-- title:
--   P2 M Ground Theory Global gen Pt  eq a1c9b3390b37: P2 M Ground Theory Global gen Pt  eq a1c9b3390b37
-- statement:
--   The P2 M Ground Theory Global gen Pt  eq a1c9b3390b37 construction uses the P2 M Ground Theory Global gen Pt  eq a1c9b3390b37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionNonconstant.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionNonconstant.lean#L55-L61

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
variable [W'.IsElliptic]

theorem P2M_GroundTheory_Global_genPt__eq_a1c9b3390b37 : ∃ h, genPt₂ K W W' = Point.some
    (algebraMap (gaussRing (gaussCurve W W')) (liftField₂ K W W') (gaussX (gaussCurve W W')))
    (algebraMap (gaussRing (gaussCurve W W')) (liftField₂ K W W') (gaussY (gaussCurve W W'))) h := by sorry

alias «GroundTheory».«Global».«genPt₂_eq» := P2M_GroundTheory_Global_genPt__eq_a1c9b3390b37
