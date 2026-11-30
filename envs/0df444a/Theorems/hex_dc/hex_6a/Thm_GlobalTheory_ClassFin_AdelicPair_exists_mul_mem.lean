-- Prove2me | Theorems.hex_dc.hex_6a.Thm_GlobalTheory_ClassFin_AdelicPair_exists_mul_mem
-- name    : GlobalTheory.ClassFin.AdelicPair.exists_mul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:16:06.090352+00:00
-- url     : https://prove2.me/theorems/dc6abf9a-d4e6-4ee4-9574-fbe4d08290f5
-- title:
--   Adelic Pair: exists mul mem
-- statement:
--   The Adelic Pair construction uses the exists mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsFiniteAdeleLikePairElementary.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsFiniteAdeleLikePairElementary.lean#L8-L18

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_95.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsFiniteAdeleLikePairElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.AdelicPair.exists_mul_mem {R : Type} [CommRing R] [Algebra ℚ R] {R₀ : Subring R}
    (h : AdelicPair R R₀) (r : R) : ∃ M : ℕ, 0 < M ∧ (M : R) * r ∈ R₀ := by sorry
