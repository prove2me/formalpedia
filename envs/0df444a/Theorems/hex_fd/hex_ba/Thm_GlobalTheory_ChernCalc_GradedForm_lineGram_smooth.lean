-- Prove2me | Theorems.hex_fd.hex_ba.Thm_GlobalTheory_ChernCalc_GradedForm_lineGram_smooth
-- name    : GlobalTheory.ChernCalc.GradedForm.lineGram_smooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:20:27.940337+00:00
-- url     : https://prove2.me/theorems/fdbaa29c-e8c9-595f-acc3-f836d5ac6ca7
-- title:
--   Graded Form: line Gram smooth
-- statement:
--   The Graded Form construction uses the line Gram smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFlagGradedLineChernFormsSmoothDbarClosed.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFlagGradedLineChernFormsSmoothDbarClosed.lean#L35-L42

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFieldDbarCohomologousTwoConnectionsStatement
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameEventuallyFrameNearComplexPointStatement
import Definitions.hex_7b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorLowerTriangularConjStatement
import Definitions.hex_5e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorPosDefPropertiesStatement
import Definitions.hex_0e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorGradedLengthSmoothStatement
import Definitions.hex_8d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTriangularEqEsymmFirstChernFormsStatement
import Definitions.hex_94.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricSmoothUnitEtaleChartStatement
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicUnitMatrixAtRationalMatrixValuesStatement
import Definitions.hex_c1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagGradedLineChernFormsSmoothDbarClosed
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.GradedForm
variable {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {ι : Type} {m : ι → ℕ}
variable [Finite ι] {E : Fr (ratOf X) m m} {H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ}

theorem GlobalTheory.ChernCalc.GradedForm.lineGram_smooth (h : IsMetricFr E H) (x : Root m) (y : CxPts X.str σ) :
    SmoothUnitAt (atlas X σ) (lineGram E H x y) y := by sorry
