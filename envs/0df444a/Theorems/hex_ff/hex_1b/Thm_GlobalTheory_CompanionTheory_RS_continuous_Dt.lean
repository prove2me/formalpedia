-- Prove2me | Theorems.hex_ff.hex_1b.Thm_GlobalTheory_CompanionTheory_RS_continuous_Dt
-- name    : GlobalTheory.CompanionTheory.RS.continuous_Dt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:18.489021+00:00
-- url     : https://prove2.me/theorems/ff1b49b8-1803-519e-bae5-58bc45f8dad0
-- title:
--   RS: continuous Dt
-- statement:
--   The RS construction uses the continuous Dt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L75-L79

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

theorem GlobalTheory.CompanionTheory.RS.continuous_Dt : Continuous Dt := by sorry
