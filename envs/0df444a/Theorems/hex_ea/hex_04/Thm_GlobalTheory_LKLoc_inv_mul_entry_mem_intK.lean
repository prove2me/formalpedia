-- Prove2me | Theorems.hex_ea.hex_04.Thm_GlobalTheory_LKLoc_inv_mul_entry_mem_intK
-- name    : GlobalTheory.LKLoc.inv_mul_entry_mem_intK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:22.109531+00:00
-- url     : https://prove2.me/theorems/ea040b39-1d63-5fbe-ba22-af894e711985
-- title:
--   LKLoc: inv mul entry mem int K
-- statement:
--   The LKLoc construction uses the inv mul entry mem int K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSubgroupFiniteCosets.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSubgroupFiniteCosets.lean#L9-L35

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_11.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSubgroupFiniteCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
open GlobalTheory GlobalTheory.LKLoc

theorem GlobalTheory.LKLoc.inv_mul_entry_mem_intK (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
    (a b : GL (Fin n) L) (C ε : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i j, ‖((a⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j‖ ≤ C)
    (hab : ∀ i j, ‖(b : Matrix (Fin n) (Fin n) L) i j - (a : Matrix (Fin n) (Fin n) L) i j‖ ≤ ε)
    (hε : n * C * ε ≤ 1) (i j : Fin n) :
    ((a⁻¹ * b : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j ∈ intK p L := by sorry
