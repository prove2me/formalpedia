-- Prove2me | Theorems.hex_ed.hex_c2.Thm_RootFieldNumerics_MS_sum_Iic
-- name    : RootFieldNumerics.MS.sum_Iic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:15:37.621137+00:00
-- url     : https://prove2.me/theorems/edc25a24-7a2d-546c-9dd8-f0068f3d1979
-- title:
--   MS: sum Iic
-- statement:
--   The MS construction uses the sum Iic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L79-L84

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

theorem RootFieldNumerics.MS.sum_Iic {N : ℕ} (i : Fin N) (f : ℕ → ℝ) : ∑ k ∈ Finset.Iic i, f k = ∑ k ∈ Finset.range (i + 1), f k := by sorry
