-- Prove2me | Theorems.hex_e9.hex_32.Thm_GlobalTheory_exists_perfectPart_algHom
-- name    : GlobalTheory.exists_perfectPart_algHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:19.808024+00:00
-- url     : https://prove2.me/theorems/e9328d3f-4ff7-5318-9fbd-7f9f8d83bd3a
-- title:
--   Global Theory: exists perfect Part alg Hom
-- statement:
--   The Global Theory construction uses the exists perfect Part alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPerfectPartAlgHomFiniteAlgebra.lean#L9-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPerfectPartAlgHomFiniteAlgebra.lean#L9-L96

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFiniteStatement
import Definitions.hex_06.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectPartAlgHomFiniteAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.exists_perfectPart_algHom : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A],
    ∃ π : A →ₐ[k] A, ((∀ a : A, IsNilpotent (a - π a)) ∧ ∀ a : A, ∃ b : A, π a = π b ^ p) := by sorry
