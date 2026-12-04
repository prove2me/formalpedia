-- Prove2me | Theorems.hex_e6.hex_91.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_eval_subst_fb2bbbbf18b8
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_eval_subst_fb2bbbbf18b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:58:05.521657+00:00
-- url     : https://prove2.me/theorems/e691d30d-e606-5837-a9bf-4bb9af07caad
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection eval subst fb2bbbbf18b8: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection eval subst fb2bbbbf18b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection eval subst fb2bbbbf18b8 construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection eval subst fb2bbbbf18b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L57-L67

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_eval_subst_fb2bbbbf18b8 (M : Matrix X Y ℤ) (f : MRing (dualBlocks Y)) (z : (Σ _ : Unit, X) → ℂ) :
    eval z (map (Int.castRingHom ℂ) (intCoordSubst M f)) = eval (intCoordPt M z) (map (Int.castRingHom ℂ) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«eval_subst» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_eval_subst_fb2bbbbf18b8
