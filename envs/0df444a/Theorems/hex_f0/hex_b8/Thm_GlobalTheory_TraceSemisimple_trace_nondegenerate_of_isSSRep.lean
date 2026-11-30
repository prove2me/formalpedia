-- Prove2me | Theorems.hex_f0.hex_b8.Thm_GlobalTheory_TraceSemisimple_trace_nondegenerate_of_isSSRep
-- name    : GlobalTheory.TraceSemisimple.trace_nondegenerate_of_isSSRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:41:04.172043+00:00
-- url     : https://prove2.me/theorems/f0b800d9-f2d3-5014-a021-0237dd82432c
-- title:
--   Trace Semisimple: trace nondegenerate of is SSRep
-- statement:
--   The Trace Semisimple construction uses the trace nondegenerate of is SSRep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceNondegenerateOfIsSSRep.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceNondegenerateOfIsSSRep.lean#L10-L20

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_21.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniNilp
import Definitions.hex_9e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerate
import Definitions.hex_51.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceFormNondegenerate
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceNondegenerateOfIsSSRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TraceSemisimple

theorem GlobalTheory.TraceSemisimple.trace_nondegenerate_of_isSSRep {Γ k : Type} [Group Γ] [Field k] [CharZero k] {n : ℕ}
    (ρ : Γ →* GL (Fin n) k) (hρ : IsSSRep ρ) (x : Matrix (Fin n) (Fin n) k) (hx : x ∈ spanAlg ρ)
    (htr : ∀ g, (x * ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)).trace = 0) : x = 0 := by sorry
