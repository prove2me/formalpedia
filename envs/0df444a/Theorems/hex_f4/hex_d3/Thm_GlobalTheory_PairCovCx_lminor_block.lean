-- Prove2me | Theorems.hex_f4.hex_d3.Thm_GlobalTheory_PairCovCx_lminor_block
-- name    : GlobalTheory.PairCovCx.lminor_block
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T21:47:58.350119+00:00
-- url     : https://prove2.me/theorems/f4d31803-5781-5f26-bb83-e68c22bf97ce
-- title:
--   Pair Cov Cx: lminor block
-- statement:
--   The Pair Cov Cx construction uses the lminor block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeMetric.lean#L55-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeMetric.lean#L55-L72

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricSetup
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramePartitionFormula
import Definitions.hex_2f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionValueCompatible
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_ec.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeMetric
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCovCx
open GlobalTheory.GradedNorm GlobalTheory.FlagCovDivCore GlobalTheory.FlagCovWeight Matrix
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.PairCovCx.lminor_block (M T : Matrix (Fin n) (Fin n) ℂ) (k : Fin (n + 1))
    (h : ∀ a b : Fin n, (b : ℕ) < k → (k : ℕ) ≤ a → T a b = 0) :
    FD.lminor (Tᴴ * M * T) k = starRingEnd ℂ (FD.lminor T k) * FD.lminor M k * FD.lminor T k := by sorry
