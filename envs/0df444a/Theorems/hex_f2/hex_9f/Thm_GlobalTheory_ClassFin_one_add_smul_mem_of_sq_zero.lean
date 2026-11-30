-- Prove2me | Theorems.hex_f2.hex_9f.Thm_GlobalTheory_ClassFin_one_add_smul_mem_of_sq_zero
-- name    : GlobalTheory.ClassFin.one_add_smul_mem_of_sq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:22.520029+00:00
-- url     : https://prove2.me/theorems/f29f5caf-6661-5228-a219-4b999e255dfc
-- title:
--   Class Fin: one add smul mem of sq zero
-- statement:
--   The Class Fin construction uses the one add smul mem of sq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/OneAddSmulMemOfSqZero.lean#L25-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/OneAddSmulMemOfSqZero.lean#L25-L49

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneAddSmulMemOfSqZero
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

theorem GlobalTheory.ClassFin.one_add_smul_mem_of_sq_zero :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsQGroup Γ →
      ∀ ε : Matrix ι ι ℂ, ε * ε = 0 → 1 + ε ∈ Γ → ∀ t : ℂ, 1 + t • ε ∈ Γ := by sorry
