-- Prove2me | Theorems.hex_e3.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_pivot_neg
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.pivot_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:11:12.037393+00:00
-- url     : https://prove2.me/theorems/e3b1fe18-ab60-4974-8d36-e75404af09d4
-- title:
--   Gram Schmidt Flag: pivot neg
-- statement:
--   The Gram Schmidt Flag construction uses the pivot neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L179-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L179-L201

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.pivot_neg (d : Fin N → ℝ) (g c : Matrix (Fin N) (Fin N) ℂ) (n : ℕ)
    (hneg : (-gramHead d n g).PosDef) (hc : c.BlockTriangular id) (hcu : IsUnit c.det)
    (k : Fin N) (hk : (k : ℕ) < n) : (gramOf d (g * c) k k).re < 0 := by sorry
