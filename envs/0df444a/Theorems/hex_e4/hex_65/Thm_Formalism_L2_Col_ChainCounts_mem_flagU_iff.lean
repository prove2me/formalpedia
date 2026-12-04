-- Prove2me | Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_ChainCounts_mem_flagU_iff
-- name    : Formalism.L2.Col.ChainCounts.mem_flagU_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:16.173563+00:00
-- url     : https://prove2.me/theorems/e4653c18-bac0-56bd-a242-a72b6dd90fa5
-- title:
--   Chain Counts: mem flag U iff
-- statement:
--   The Chain Counts construction uses the mem flag U iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L242-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L242-L245

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.ChainCounts.mem_flagU_iff {N : ℕ} {M : ℕ → Submodule (𝓞 E) (Sp E N)} {e : ℕ → Sp E N} {r : ℕ} {st : Set ℕ}
    {κ : Sp E N ≃ₗ[E] Sp E N} :
    κ ∈ LocE.flagU M e r st ↔ (∀ s ∈ st, κ ∈ stabL E N (M s)) ∧ ∀ s < r, κ ∈ stabL E N (M s) ∧ κ (e s) - e s ∈ M s := by sorry
