-- Prove2me | Theorems.hex_f7.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of_keys
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_keys
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:56:51.739385+00:00
-- url     : https://prove2.me/theorems/f7d02fa7-8ab5-5059-a504-b88090b4c016
-- title:
--   Trace Integrality: ms Count of keys
-- statement:
--   The Trace Integrality construction uses the ms Count of keys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsKey.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsKey.lean#L95-L99

import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_keys (D : D7) (C₀ : ℝ) (hC : 1 ≤ C₀)
    (h : ∀ u : D.what₂.Word,
      (∀ i ≤ D.R.m, KeyBound (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (msLat D u C₀ (D.R.N i))) ∧
      KeyBound D.sp.X' 1 (msLat D u C₀ (D.R.N D.R.m - 1))) : MsCount D C₀ := by sorry
