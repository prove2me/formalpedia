-- Prove2me | Theorems.hex_e6.hex_7e.Thm_GlobalTheory_CompanionTheory_RsWhittaker_adelicChar_neg_of_integral
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.adelicChar_neg_of_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:17.968456+00:00
-- url     : https://prove2.me/theorems/e67e3de4-3309-5823-85f7-a5589217bc4d
-- title:
--   Rs Whittaker: adelic Char neg of integral
-- statement:
--   The Rs Whittaker construction uses the adelic Char neg of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L145-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L145-L158

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GlobalTheory.CompanionTheory.RsWhittaker.adelicChar_neg_of_integral {x : 𝔸[ℚ]} (hx : x.2 ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) :
    ((adelicChar ℚ (-x) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (RationalIdeles.realEquiv x.1 : ℝ)) := by sorry
