-- Prove2me | Theorems.hex_f2.hex_6f.Thm_GlobalTheory_LatValUnr_prime_eq_of_mem
-- name    : GlobalTheory.LatValUnr.prime_eq_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:46:32.161528+00:00
-- url     : https://prove2.me/theorems/f26f0862-c547-5844-866b-d1fd96dce068
-- title:
--   Lat Val Unr: prime eq of mem
-- statement:
--   The Lat Val Unr construction uses the prime eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityUnramifiedOfJetIntegralit.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityUnramifiedOfJetIntegralit.lean#L109-L117

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr

theorem GlobalTheory.LatValUnr.prime_eq_of_mem {A : Type} [CommRing A] {v : Ideal A} (hv : v.IsPrime) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpv : (p : A) ∈ v) (hqv : (q : A) ∈ v) : p = q := by sorry
