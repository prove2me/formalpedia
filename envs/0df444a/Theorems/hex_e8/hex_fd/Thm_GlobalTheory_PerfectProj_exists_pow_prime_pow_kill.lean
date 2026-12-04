-- Prove2me | Theorems.hex_e8.hex_fd.Thm_GlobalTheory_PerfectProj_exists_pow_prime_pow_kill
-- name    : GlobalTheory.PerfectProj.exists_pow_prime_pow_kill
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:54:01.067059+00:00
-- url     : https://prove2.me/theorems/e8fd6dbc-7942-5c7b-9f70-882095bbd470
-- title:
--   Perfect Proj: exists pow prime pow kill
-- statement:
--   The Perfect Proj construction uses the exists pow prime pow kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectProjectionNaturalIdempotentReduced.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectProjectionNaturalIdempotentReduced.lean#L8-L16

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_09.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectProjectionNaturalIdempotentReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PerfectProj

theorem GlobalTheory.PerfectProj.exists_pow_prime_pow_kill (p : ℕ) (hp : 1 < p) (k B : Type) [Field k] [CommRing B]
    [Algebra k B] [Module.Finite k B] :
    ∃ r : ℕ, ∀ x : B, IsNilpotent x → x ^ (p ^ r) = 0 := by sorry
