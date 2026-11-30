-- Prove2me | Theorems.hex_e8.hex_e2.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_norm_wt_le
-- name    : FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.norm_wt_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:11:14.972407+00:00
-- url     : https://prove2.me/theorems/e8e2c655-1f34-5216-8a33-fb6d28e5ceac
-- title:
--   Cone B: norm wt le
-- statement:
--   The Cone B construction uses the norm wt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L67-L81

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FreeSingleHomotopyEquivDiscreteChains FreeSingleHomotopyEquivDiscreteChains.UpperTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
open MeasureTheory
variable {ι : Type} [Fintype ι]

theorem FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.norm_wt_le (κ : ι → ℤ) (e : ℕ) (s : ι → ℂ) : ‖wt κ e s‖ ≤ (1 + ‖s‖) ^ (2 * e * Fintype.card ι) := by sorry
