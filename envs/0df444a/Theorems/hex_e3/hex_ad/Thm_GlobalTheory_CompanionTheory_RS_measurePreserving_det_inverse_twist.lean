-- Prove2me | Theorems.hex_e3.hex_ad.Thm_GlobalTheory_CompanionTheory_RS_measurePreserving_det_inverse_twist
-- name    : GlobalTheory.CompanionTheory.RS.measurePreserving_det_inverse_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:31.790541+00:00
-- url     : https://prove2.me/theorems/e3adbe50-eeec-5191-9ad6-bf041dfa93cf
-- title:
--   RS: measure Preserving det inverse twist
-- statement:
--   The RS construction uses the measure Preserving det inverse twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L162-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L162-L188

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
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
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RS.measurePreserving_det_inverse_twist {μ : Measure G2} [μ.IsHaarMeasure] : MeasurePreserving inv2 μ μ := by sorry
