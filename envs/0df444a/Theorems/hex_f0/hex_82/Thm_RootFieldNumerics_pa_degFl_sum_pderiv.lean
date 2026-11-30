-- Prove2me | Theorems.hex_f0.hex_82.Thm_RootFieldNumerics_pa_degFl_sum_pderiv
-- name    : RootFieldNumerics.pa_degFl_sum_pderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:48.479123+00:00
-- url     : https://prove2.me/theorems/f082cf7c-5425-49dc-8348-503968ee88f4
-- title:
--   Root Field Numerics: pa deg Fl sum pderiv
-- statement:
--   The Root Field Numerics construction uses the pa deg Fl sum pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ShiftPowerSumMul.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ShiftPowerSumMul.lean#L27-L49

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
import Definitions.hex_f3.hex_15.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegFlPowerSumMul
import Definitions.hex_58.hex_7e.Def_Development_WeilBound_CoreStatements_FlagImmersions_ShiftPowerSumMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics

theorem RootFieldNumerics.pa_degFl_sum_pderiv {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (s : Finset (Fin N)) (τ σ : Ψ) (k : ℕ)
    (Q : RP Ψ N) (hk : 1 ≤ k) :
    degFl (∑ i ∈ s, pderiv (σ, i) (pk τ k * Q)) =
      if σ = τ then k * degFl ((∑ i ∈ s, X (τ, i) ^ (k - 1)) * Q) else 0 := by sorry
