-- Prove2me | Theorems.hex_e7.hex_c3.Thm_GlobalTheory_NewPrime_LocalRing_exists_primitive
-- name    : GlobalTheory.NewPrime.LocalRing.exists_primitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:57:36.151152+00:00
-- url     : https://prove2.me/theorems/e7c3820b-3962-55a8-ae50-345a0aa9910f
-- title:
--   Local Ring: exists primitive
-- statement:
--   The Local Ring construction uses the exists primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L121-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L121-L142

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing

theorem GlobalTheory.NewPrime.LocalRing.exists_primitive {k L ι : Type} [Field k] [Finite k] [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] [Finite ι] (b : ι → L) :
    ∃ α : L, ∀ q, ∃ p : k[X], aeval α p = b q := by sorry
