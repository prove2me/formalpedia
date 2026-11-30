-- Prove2me | Theorems.hex_e3.hex_53.Thm_P2M_GlobalTheory_EigDir_coeff_psTrunc__10f7420252df
-- name    : P2M_GlobalTheory_EigDir_coeff_psTrunc__10f7420252df
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:47:44.71962+00:00
-- url     : https://prove2.me/theorems/e3532923-1c51-47a4-ac02-80ef6e65ce70
-- title:
--   P2 M Global Theory Eig Dir coeff ps Trunc  10f7420252df: P2 M Global Theory Eig Dir coeff ps Trunc  10f7420252df
-- statement:
--   The P2 M Global Theory Eig Dir coeff ps Trunc  10f7420252df construction uses the P2 M Global Theory Eig Dir coeff ps Trunc  10f7420252df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartDirectionsAreEigenvectors.lean#L90-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartDirectionsAreEigenvectors.lean#L90-L104

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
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
open GlobalTheory GlobalTheory.EigDir
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FrameTangent
variable {S : Type} [CommRing S] {κ : Type}

theorem P2M_GlobalTheory_EigDir_coeff_psTrunc__10f7420252df {ιt : Type} [Fintype ιt] [DecidableEq ιt] (m : ℕ) (f : MvPowerSeries ιt S) (e : ιt →₀ ℕ)
    (he : e.degree ≤ m) : MvPolynomial.coeff e (psTrunc m f) = MvPowerSeries.coeff e f := by sorry

alias «GlobalTheory».«EigDir».«coeff_psTrunc'» := P2M_GlobalTheory_EigDir_coeff_psTrunc__10f7420252df
