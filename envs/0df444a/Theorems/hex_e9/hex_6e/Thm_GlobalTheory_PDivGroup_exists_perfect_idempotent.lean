-- Prove2me | Theorems.hex_e9.hex_6e.Thm_GlobalTheory_PDivGroup_exists_perfect_idempotent
-- name    : GlobalTheory.PDivGroup.exists_perfect_idempotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:47:01.877856+00:00
-- url     : https://prove2.me/theorems/e96e6960-c075-5de5-9105-382e534bb083
-- title:
--   PDiv Group: exists perfect idempotent
-- statement:
--   The PDiv Group construction uses the exists perfect idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPerfectIdempotent.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPerfectIdempotent.lean#L14-L33

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_07.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectPartAlgHomFiniteAlgebraStatement
import Definitions.hex_76.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectProjectionNaturalIdempotentReducedStatement
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorSquarePerfectProjectionStatement
import Definitions.hex_ea.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.exists_perfect_idempotent (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (G : PDivGroup p k) :
    ∃ e : G ⟶ G, e ≫ e = e ∧ (∀ (n : ℕ) (a : G.A n), IsNilpotent (a - e.app n a)) ∧
      ∀ (n : ℕ) (a : G.A n), IsNilpotent (e.app n a) → e.app n a = 0 := by sorry
