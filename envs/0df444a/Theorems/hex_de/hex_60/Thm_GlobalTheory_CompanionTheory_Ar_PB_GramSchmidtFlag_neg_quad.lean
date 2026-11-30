-- Prove2me | Theorems.hex_de.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_neg_quad
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.neg_quad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:29.188592+00:00
-- url     : https://prove2.me/theorems/de60467a-72ec-41c8-989e-e263cc392b6a
-- title:
--   Gram Schmidt Flag: neg quad
-- statement:
--   The Gram Schmidt Flag construction uses the neg quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L146-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L146-L177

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.neg_quad (d : Fin N → ℝ) (g : Matrix (Fin N) (Fin N) ℂ) (n : ℕ)
    (hneg : (-gramHead d n g).PosDef) (y : Fin N → ℂ) (hy : y ≠ 0)
    (hs : ∀ a : Fin N, n ≤ (a : ℕ) → y a = 0) :
    (star y ⬝ᵥ (gramOf d g *ᵥ y)).re < 0 := by sorry
