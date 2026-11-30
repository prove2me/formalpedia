-- Prove2me | Theorems.hex_f4.hex_61.Thm_RootFieldNumerics_MS_sum_grLog
-- name    : RootFieldNumerics.MS.sum_grLog
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:15:37.300674+00:00
-- url     : https://prove2.me/theorems/f46126bf-358f-5923-9e48-7a2ebf444e0f
-- title:
--   MS: sum gr Log
-- statement:
--   The MS construction uses the sum gr Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L54-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L54-L77

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.MS

theorem RootFieldNumerics.MS.sum_grLog {p q : ℕ} {Γ : Matrix (Fin p) (Fin p) ℂ} {Γ' : Matrix (Fin q) (Fin q) ℂ} (h : Γ.PosDef) (h' : Γ'.PosDef)
    (n : ℕ) (hn : n ≤ p + q) : ∑ k ∈ Finset.range n, grLog Γ Γ' k =
      if n ≤ p then Real.log (leadMinor Γ n) / 2
      else Real.log (leadMinor Γ p) / 2 + (Real.log (leadMinor Γ' (p + q - n)) - Real.log (leadMinor Γ' q)) / 2 := by sorry
