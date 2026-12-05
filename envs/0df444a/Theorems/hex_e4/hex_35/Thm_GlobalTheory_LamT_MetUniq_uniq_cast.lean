-- Prove2me | Theorems.hex_e4.hex_35.Thm_GlobalTheory_LamT_MetUniq_uniq_cast
-- name    : GlobalTheory.LamT.MetUniq.uniq_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:45:01.721055+00:00
-- url     : https://prove2.me/theorems/e4356fd6-1390-5e04-8ceb-1034c10a55a5
-- title:
--   Met Uniq: uniq cast
-- statement:
--   The Met Uniq construction uses the uniq cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MetricDataUnique.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MetricDataUnique.lean#L24-L34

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
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_a4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ScaledBaseChangeFibreSectionCalculus
import Definitions.hex_3a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataBaseChangeKeyPullbackStatement
import Definitions.hex_22.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsAppellHumbertUniformisationOfKeyDatumIsoStatement
import Definitions.hex_a0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaSectionNormAndHermitianFormIndepUniformisatStatement
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricDataUnique
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
open GlobalTheory GlobalTheory.LamT GlobalTheory.LamT.MetUniq

theorem GlobalTheory.LamT.MetUniq.uniq_cast (x : KeyIn ℂ) (g : ℕ) (hg : x.P.g = g) (u : HolUnif x.P.A x.P.L g) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (χ : u.Λ → ℂ) (θ : (Fin g → ℂ) → ℂ) (Fd : Set (Fin g → ℂ)) (u' : HolUnif x.P.A x.P.L x.P.g)
    (Hm' : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (χ' : u'.Λ → ℂ) (θ' : (Fin x.P.g → ℂ) → ℂ) (Fd' : Set (Fin x.P.g → ℂ))
    (h : u.IsAH Hm χ ∧ u.IsRig x.rig ∧ u.IsFn x.th θ ∧ IsAddFundamentalDomain u.Λ Fd volume)
    (h' : u'.IsAH Hm' χ' ∧ u'.IsRig x.rig ∧ u'.IsFn x.th θ' ∧ IsAddFundamentalDomain u'.Λ Fd' volume) :
    (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re)) / (volume Fd).toReal =
      (∫ z in Fd', ‖θ' z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm' z z).re)) / (volume Fd').toReal ∧
    ∀ (v w : epsR ℂ ⟶ x.P.A) (V W : Fin g → ℂ) (V' W' : Fin x.P.g → ℂ), IsTangent v → IsTangent w → u.IsDiff V v →
      u.IsDiff W w → u'.IsDiff V' v → u'.IsDiff W' w → hermForm Hm V W = hermForm Hm' V' W' := by sorry
