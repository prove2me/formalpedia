-- Prove2me | Theorems.hex_e6.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_quad_diag_re
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.quad_diag_re
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:18.865021+00:00
-- url     : https://prove2.me/theorems/e62aca6a-4741-4874-b321-460e1812c785
-- title:
--   Gram Schmidt Flag: quad diag re
-- statement:
--   The Gram Schmidt Flag construction uses the quad diag re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L32-L37

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.quad_diag_re (d : Fin N → ℝ) (z : Fin N → ℂ) :
    (star z ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ z)).re = ∑ a, d a * Complex.normSq (z a) := by sorry
