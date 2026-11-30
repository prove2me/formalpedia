-- Prove2me | Theorems.hex_f4.hex_04.Thm_GlobalTheory_T_etale_unique_prime_le_map_maximal
-- name    : GlobalTheory.T.etale_unique_prime_le_map_maximal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:32.609455+00:00
-- url     : https://prove2.me/theorems/f4043a1b-f26c-4612-b4e2-6591218052c4
-- title:
--   T: etale unique prime le map maximal
-- statement:
--   The T construction uses the etale unique prime le map maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleUniquePrimeLeMapMaximalStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleUniquePrimeLeMapMaximalStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ea.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleUniquePrimeLeMapMaximal
import Mathlib
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleUniquePrimeLeMapMaximalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_unique_prime_le_map_maximal : ∀ (B A : Type) [CommRing B] [CommRing A] [Algebra B A] [Algebra.Etale B A] (P : Ideal B), P.IsMaximal → ∀ (Q : Ideal A), (∀ Q' : Ideal A, Q'.IsPrime → P.map (algebraMap B A) ≤ Q' → Q' = Q) → Q ≤ P.map (algebraMap B A) := by sorry
