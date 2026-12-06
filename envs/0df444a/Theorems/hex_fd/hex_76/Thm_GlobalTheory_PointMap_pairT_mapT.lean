-- Prove2me | Theorems.hex_fd.hex_76.Thm_GlobalTheory_PointMap_pairT_mapT
-- name    : GlobalTheory.PointMap.pairT_mapT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:50:20.659877+00:00
-- url     : https://prove2.me/theorems/fd76b151-9c0c-517e-a421-cdd08eed2cea
-- title:
--   Point Map: pair T map T
-- statement:
--   The Point Map construction uses the pair T map T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairTAdjTLeft.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairTAdjTLeft.lean#L45-L47

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_71.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RosatiAdjIffLamEq
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumBLieMemHtLatIffOfPointOver
import Definitions.hex_f6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTorusLeLieSpan
import Definitions.hex_8e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairTAdjTLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PointMap
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P P' : Point p v O Λ)
variable [IsAlgClosed C] [CharZero C]

theorem GlobalTheory.PointMap.pairT_mapT (α : P.A.A ⟶ P'.A.A) [IsMonHom α] (s : P.T) (t : P'.T) :
    pairT P'.A P'.eps (mapT P P' α s) t = pairT P.A P.eps s (adjT P P' α t) := by sorry
