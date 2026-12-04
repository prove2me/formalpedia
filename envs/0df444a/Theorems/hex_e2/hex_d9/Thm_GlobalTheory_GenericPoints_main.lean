-- Prove2me | Theorems.hex_e2.hex_d9.Thm_GlobalTheory_GenericPoints_main
-- name    : GlobalTheory.GenericPoints.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:50:55.967766+00:00
-- url     : https://prove2.me/theorems/e2d9cf76-cb91-5319-86c6-0294c794f5ff
-- title:
--   Generic Points: main
-- statement:
--   The Generic Points construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GenericPointsConstantPointsFormalSumValues.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GenericPointsConstantPointsFormalSumValues.lean#L18-L25

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstPtsAddSmul
import Definitions.hex_82.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantPointFrameIsFrameWithRigidificationStatement
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSectionValuesFormalThetaSumStatement
import Definitions.hex_ce.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulEqZeroOfRelation
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Definitions.hex_51.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GenericPointsConstantPointsFormalSumValues
import Theorems.hex_bb.hex_7a.Thm_GlobalTheory_ConstFrame_main
import Theorems.hex_47.hex_df.Thm_GlobalTheory_ConstSpan_main
import Theorems.hex_86.hex_06.Thm_GlobalTheory_ConstTerm_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.GenericPoints

theorem GlobalTheory.GenericPoints.main : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (b : O →+* ℂ) (a : ArcIn D l β ℂ b) (χ : Sp ℂ⟦X⟧ ⟶ Y.X) (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) (Λ : GtAn a) (Ξ : ConstPts W Λ) , ∃ Φ : GenPts Λ.A W.t gen, Ξ.IsGen Φ := by sorry
