-- Prove2me | Theorems.hex_e8.hex_5d.Thm_GlobalTheory_CharDepth_sum_log_div_log_le_of_rpow_le_prod
-- name    : GlobalTheory.CharDepth.sum_log_div_log_le_of_rpow_le_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T21:19:37.897886+00:00
-- url     : https://prove2.me/theorems/e85d5f77-a8c7-5542-a95e-5203100991e9
-- title:
--   Char Depth: sum log div log le of rpow le prod
-- statement:
--   The Char Depth construction uses the sum log div log le of rpow le prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartDepthLeResidueCharTwo.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartDepthLeResidueCharTwo.lean#L23-L30

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_7d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_VVAlgebraMapNonnegDvr
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSplitPlacesConjStable
import Definitions.hex_78.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartColengthBoundPrimeTwoStatement
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartDepthLeOfCharacterFlagsStatement
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegersStatement
import Definitions.hex_67.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVRStatement
import Definitions.hex_b3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFlagCharactersLeadingMinorsColengthStatement
import Definitions.hex_00.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersLeadingMinorsGeHodgeTateStatement
import Definitions.hex_86.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HodgeTateInclusionIntegralChartStatement
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRingStatement
import Definitions.hex_d7.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDepthLeResidueCharTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CharDepth

theorem GlobalTheory.CharDepth.sum_log_div_log_le_of_rpow_le_prod {ι : Type} (S : Finset ι) (x : ι → ℝ) (r B : ℝ) (hr0 : 0 < r)
    (hr1 : r < 1) (hx : ∀ i ∈ S, x i ≠ 0) (h : r ^ B ≤ ∏ i ∈ S, x i) :
    ∑ i ∈ S, Real.log (x i) / Real.log r ≤ B := by sorry
