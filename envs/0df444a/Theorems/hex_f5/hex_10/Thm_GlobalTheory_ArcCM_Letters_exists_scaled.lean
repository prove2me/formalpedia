-- Prove2me | Theorems.hex_f5.hex_10.Thm_GlobalTheory_ArcCM_Letters_exists_scaled
-- name    : GlobalTheory.ArcCM.Letters.exists_scaled
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:33.715204+00:00
-- url     : https://prove2.me/theorems/f510eea0-b7c9-5d6d-bc2f-dae11c63b2c6
-- title:
--   Letters: exists scaled
-- statement:
--   The Letters construction uses the exists scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsScaled.lean#L23-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsScaled.lean#L23-L50

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_9e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLamLettersIsGood
import Definitions.hex_10.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLamObjGoodOfCmObj
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_30.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignatureStatement
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsSplit
import Definitions.hex_bb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcPointTangentPart
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.Letters

theorem GlobalTheory.ArcCM.Letters.exists_scaled {R : Type} [CommRing R] [IsDomain R] {D₀ : Out.DegPre R} {n : ℕ}
    {sB : ∀ T : Over (Sp R), (T ⟶ D₀.P.A) → Out.GtPt D₀ T} (h : IsSplit D₀ n sB) (r : R) {w : epsR R ⟶ D₀.P.A}
    (hw : IsTangent w) : ∃ ν, GtTanR ν ∧ Out.GtPt.IsPull (spMap (epsScaleR r)) (sB (epsR R) w) ν := by sorry
