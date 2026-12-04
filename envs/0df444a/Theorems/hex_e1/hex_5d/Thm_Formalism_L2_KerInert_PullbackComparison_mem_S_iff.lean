-- Prove2me | Theorems.hex_e1.hex_5d.Thm_Formalism_L2_KerInert_PullbackComparison_mem_S_iff
-- name    : Formalism.L2.KerInert.PullbackComparison.mem_S_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:47:28.097856+00:00
-- url     : https://prove2.me/theorems/e15d4bae-b49e-5aeb-a21a-8cd0bbf0280e
-- title:
--   Pullback Comparison: mem S iff
-- statement:
--   The Pullback Comparison construction uses the mem S iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L222-L226

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.mem_S_iff (d : Mono D N N') (n : ℕ) :
    d ∈ Finset.finsuppAntidiag Finset.univ n ↔ d.degree = n := by sorry
