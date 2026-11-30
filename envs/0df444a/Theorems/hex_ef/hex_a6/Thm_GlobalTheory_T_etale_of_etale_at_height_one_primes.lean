-- Prove2me | Theorems.hex_ef.hex_a6.Thm_GlobalTheory_T_etale_of_etale_at_height_one_primes
-- name    : GlobalTheory.T.etale_of_etale_at_height_one_primes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:17:52.799158+00:00
-- url     : https://prove2.me/theorems/efa66009-ee29-54cc-9e20-8aac4615e700
-- title:
--   T: etale of etale at height one primes
-- statement:
--   The T construction uses the etale of etale at height one primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleAtHeightOnePrimesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleAtHeightOnePrimesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_of_etale_at_height_one_primes : ∀ (R A : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A], ¬ IsField R → (∀ (p : Ideal R) [p.IsPrime], p.height = 1 → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → Algebra.Etale R A := by sorry
