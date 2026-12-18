-- Prove2me | Theorems.hex_f9.hex_5c.Thm_GlobalTheory_TrueGeo_InducedSemiPos_semiPos_iff_of_induced
-- name    : GlobalTheory.TrueGeo.InducedSemiPos.semiPos_iff_of_induced
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:34:08.780878+00:00
-- url     : https://prove2.me/theorems/f95c9da1-bbc3-52f5-810a-d9eec584e67a
-- title:
--   Induced Semi Pos: semi Pos iff of induced
-- statement:
--   The Induced Semi Pos construction uses the semi Pos iff of induced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiPosIffOfInduced.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiPosIffOfInduced.lean#L19-L20

import Mathlib
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_c4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonRefinementModels
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopOfInduced
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosIffOfInduced
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.TrueGeo GlobalTheory.ArInt ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedSemiPos

theorem GlobalTheory.TrueGeo.InducedSemiPos.semiPos_iff_of_induced : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (P : TrueGeo.Model Y) (L : HermLB P.p) (k : ℕ+) (cf : HeightOneSpectrum (𝓞 F) → ℝ), A.Induced P L k cf → (A.SemiPos ↔ L.SemiPos Y.dim) := by sorry
