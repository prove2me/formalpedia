-- Prove2me | Theorems.hex_ee.hex_04.Thm_GlobalTheory_LamT_OrthoBound_norm_diag_of_triangular
-- name    : GlobalTheory.LamT.OrthoBound.norm_diag_of_triangular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:09:26.878719+00:00
-- url     : https://prove2.me/theorems/ee04cf44-7040-55db-87b7-b59ddcb13b56
-- title:
--   Ortho Bound: norm diag of triangular
-- statement:
--   The Ortho Bound construction uses the norm diag of triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CuspFormValueLeSupNormAtOrthonormalFrame.lean#L29-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CuspFormValueLeSupNormAtOrthonormalFrame.lean#L29-L56

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormSectionEqFlagDomainNorm
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_43.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricDataUniqueStatement
import Definitions.hex_0e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricChangeOfFrameStatement
import Definitions.hex_65.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalarStatement
import Definitions.hex_06.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOrthonormalFrameBorelChangeComplexFramedPoStatement
import Definitions.hex_17.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CuspFormValueLeSupNormAtOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.LamT GlobalTheory.LamT.OrthoBound

theorem GlobalTheory.LamT.OrthoBound.norm_diag_of_triangular {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℂ) (κ : ℝ) (hκ : 0 < κ)
    (hY : ∀ i j, j < i → Y i j = 0) (h : Y.conjTranspose * ((κ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) * Y = 1)
    (i : Fin m) : ‖Y i i‖ = (Real.sqrt κ)⁻¹ := by sorry
