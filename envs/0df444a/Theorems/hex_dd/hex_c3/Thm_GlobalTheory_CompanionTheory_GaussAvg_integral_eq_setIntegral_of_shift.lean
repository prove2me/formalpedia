-- Prove2me | Theorems.hex_dd.hex_c3.Thm_GlobalTheory_CompanionTheory_GaussAvg_integral_eq_setIntegral_of_shift
-- name    : GlobalTheory.CompanionTheory.GaussAvg.integral_eq_setIntegral_of_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:01.429308+00:00
-- url     : https://prove2.me/theorems/ddc35d48-4e9a-539a-95ee-3b3b0c63fdf5
-- title:
--   Gauss Avg: integral eq set Integral of shift
-- statement:
--   The Gauss Avg construction uses the integral eq set Integral of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerBoundQuadraticExtension.lean#L55-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerBoundQuadraticExtension.lean#L55-L123

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_2f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtension
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussAvg
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.CompanionTheory.GaussAvg.integral_eq_setIntegral_of_shift (μ : Measure G) [μ.IsAddHaarMeasure] [SFinite μ]
    (M : AddSubgroup G) (hMc : IsCompact (M : Set G)) (hMo : IsOpen (M : Set G))
    (f : G → ℂ) (hf : Integrable f μ) (θ : G → G → Circle)
    (hθc : Continuous (Function.uncurry θ)) (hθa : ∀ u r s, θ u (r + s) = θ u r * θ u s)
    (hsh : ∀ r ∈ M, ∀ u, f (u + r) = f u * (θ u r : ℂ)) :
    ∫ u, f u ∂μ = ∫ u in {u : G | ∀ r ∈ M, θ u r = 1}, f u ∂μ := by sorry
