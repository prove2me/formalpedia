-- Prove2me | Theorems.hex_e1.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_keyBound_of_shortAt
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.keyBound_of_shortAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:02:41.564689+00:00
-- url     : https://prove2.me/theorems/e109b0c6-fcb5-5523-821e-9c0bf892c55a
-- title:
--   Trace Integrality: key Bound of short At
-- statement:
--   The Trace Integrality construction uses the key Bound of short At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsShort.lean#L43-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsShort.lean#L43-L64

import Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.keyBound_of_shortAt (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (hC : 3 ≤ C₀) (S : HSpace D.host.E) (q n : ℕ)
    (hn : 1 ≤ n) (hr : S.rank = n) (h : ShortAt D u C₀ S q n) : KeyBound S q (msLat D u C₀ n) := by sorry
