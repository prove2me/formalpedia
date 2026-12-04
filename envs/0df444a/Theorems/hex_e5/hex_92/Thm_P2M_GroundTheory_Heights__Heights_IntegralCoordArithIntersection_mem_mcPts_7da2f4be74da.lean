-- Prove2me | Theorems.hex_e5.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:50:37.203029+00:00
-- url     : https://prove2.me/theorems/e592bcfe-233e-590a-9c2a-5f7722635b6b
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection mem mc Pts 7da2f4be74da: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection mem mc Pts 7da2f4be74da
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection mem mc Pts 7da2f4be74da construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection mem mc Pts 7da2f4be74da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L78-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L78-L93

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
variable {A : Matrix X Y ℤ} {B : Matrix Y X ℤ}

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da (hAB : A * B = 1) (hBA : B * A = 1) (Q : Ideal (MRing (dualBlocks X)))
    (z₂ : (Σ _ : Unit, Y) → ℂ) :
    z₂ ∈ mcPts (Q.comap (intCoordSubst A)) ↔ intCoordPt B z₂ ∈ mcPts Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«mem_mcPts» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da
