-- Prove2me | Theorems.hex_e6.hex_d8.Thm_GlobalTheory_SquarefreeFibre_algebraMap_norm_mem_span
-- name    : GlobalTheory.SquarefreeFibre.algebraMap_norm_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:09:52.4247+00:00
-- url     : https://prove2.me/theorems/e6d805fd-49cc-44a2-8753-789d17fb3d5c
-- title:
--   Squarefree Fibre: algebra Map norm mem span
-- statement:
--   The Squarefree Fibre construction uses the algebra Map norm mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSquarefreePolyDistinctZerosOnCurve.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSquarefreePolyDistinctZerosOnCurve.lean#L8-L23

import Mathlib
import Definitions.hex_ed.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedFibresAlmostAllStatement
import Definitions.hex_29.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SquarefreeFibre

theorem GlobalTheory.SquarefreeFibre.algebraMap_norm_mem_span {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (g : S) :
    algebraMap R S (Algebra.norm R g) ∈ Ideal.span {g} := by sorry
