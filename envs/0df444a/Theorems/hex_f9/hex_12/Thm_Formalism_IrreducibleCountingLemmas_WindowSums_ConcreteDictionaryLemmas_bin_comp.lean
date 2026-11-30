-- Prove2me | Theorems.hex_f9.hex_12.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_bin_comp
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.bin_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:47:16.738478+00:00
-- url     : https://prove2.me/theorems/f9124275-a37f-4d66-97dc-1103a860bf20
-- title:
--   Concrete Dictionary Lemmas: bin comp
-- statement:
--   The Concrete Dictionary Lemmas construction uses the bin comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L84-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L84-L108

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.bin_comp (a b : ℤ_[l]) :
    subst (brk l b) (binomialSeries ℤ_[l] a) = binomialSeries ℤ_[l] (a * b) := by sorry
