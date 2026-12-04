-- Prove2me | Theorems.hex_ee.hex_43.Thm_P2M_GlobalTheory_GenericPoints_sval_trans__5c7d53c2b0ab
-- name    : P2M_GlobalTheory_GenericPoints_sval_trans__5c7d53c2b0ab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:52.766505+00:00
-- url     : https://prove2.me/theorems/ee43fdac-2f36-5501-bdf5-11fb0c4afbb6
-- title:
--   P2 M Global Theory Generic Points sval trans  5c7d53c2b0ab: P2 M Global Theory Generic Points sval trans  5c7d53c2b0ab
-- statement:
--   The P2 M Global Theory Generic Points sval trans  5c7d53c2b0ab construction uses the P2 M Global Theory Generic Points sval trans  5c7d53c2b0ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean#L114-L122

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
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
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] {Y Z : Scheme.{0}} {L : LB Z}

theorem P2M_GlobalTheory_GenericPoints_sval_trans__5c7d53c2b0ab {p : Y ⟶ Z} {m : ℕ} (s : SecP L p m) (y : Sp R ⟶ Y) {i j : L.ι} (hi : ⊤ ≤ (y ≫ p) ⁻¹ᵁ L.U i)
    (hj : ⊤ ≤ (y ≫ p) ⁻¹ᵁ L.U j) :
    ArcPts.sval s y i = valR (y ≫ p) (L.U i ⊓ L.U j) (L.g i j).val ^ m * ArcPts.sval s y j := by sorry

alias «GlobalTheory».«GenericPoints».«sval_trans'» := P2M_GlobalTheory_GenericPoints_sval_trans__5c7d53c2b0ab
