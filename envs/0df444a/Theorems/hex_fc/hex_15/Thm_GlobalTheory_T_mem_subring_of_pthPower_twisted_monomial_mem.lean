-- Prove2me | Theorems.hex_fc.hex_15.Thm_GlobalTheory_T_mem_subring_of_pthPower_twisted_monomial_mem
-- name    : GlobalTheory.T.mem_subring_of_pthPower_twisted_monomial_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:53:27.824689+00:00
-- url     : https://prove2.me/theorems/fc15d181-f7fa-5279-9e9c-68d74209d52c
-- title:
--   T: mem subring of pth Power twisted monomial mem
-- statement:
--   The T construction uses the mem subring of pth Power twisted monomial mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubringOfPthPowerTwistedMonomialMemStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSubringOfPthPowerTwistedMonomialMemStatement.lean#L7-L8

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubringOfPthPowerTwistedMonomialMem
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_39.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubringOfPthPowerTwistedMonomialMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_subring_of_pthPower_twisted_monomial_mem : ∀ (K : Type) [Field K] (p : ℕ) (A : Subring K) (n : ℕ) (x : Fin n → Kˣ) (I J : Finset (Fin n)) (t : Kˣ) (r : Fin n → ℕ) (g : K), 0 < p → AlgChart A x → (∀ j, r j < p) → g ^ p * ((t ^ p * ∏ j ∈ J, x j ^ r j : Kˣ) : K) / ∏ j ∈ I \ J, (x j : K) ∈ A → g * t / ∏ j ∈ I \ J, (x j : K) ∈ A := by sorry
