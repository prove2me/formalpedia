-- Prove2me | Theorems.hex_fe.hex_f7.Thm_GlobalTheory_T_abelianVariety_topSelfIntersection_ample_pos
-- name    : GlobalTheory.T.abelianVariety_topSelfIntersection_ample_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:29:08.740235+00:00
-- url     : https://prove2.me/theorems/fef78d88-e35e-5407-9fe7-870b54b96ad0
-- title:
--   T: abelian Variety top Self Intersection ample pos
-- statement:
--   The T construction uses the abelian Variety top Self Intersection ample pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyTopSelfIntersectionAmplePosStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyTopSelfIntersectionAmplePosStatement.lean#L10-L11

import Mathlib
import Definitions.hex_07.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyTopSelfIntersectionAmplePos
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyTopSelfIntersectionAmplePosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelianVariety_topSelfIntersection_ample_pos : ∀ (K : Type) [Field K] (A : AbVar K) (c : Pic A.X.left), IsAmpleCls c → ∀ (J : Type) [Fintype J], Fintype.card J = A.dim → 0 < inter A (fun _ : J => c) := by sorry
