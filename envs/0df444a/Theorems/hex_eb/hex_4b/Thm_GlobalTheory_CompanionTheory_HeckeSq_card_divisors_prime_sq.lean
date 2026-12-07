-- Prove2me | Theorems.hex_eb.hex_4b.Thm_GlobalTheory_CompanionTheory_HeckeSq_card_divisors_prime_sq
-- name    : GlobalTheory.CompanionTheory.HeckeSq.card_divisors_prime_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:32.266109+00:00
-- url     : https://prove2.me/theorems/eb4bf51b-b764-575f-988d-7631db870142
-- title:
--   Hecke Sq: card divisors prime sq
-- statement:
--   The Hecke Sq construction uses the card divisors prime sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSquareCoefficientLeDivisorBound.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSquareCoefficientLeDivisorBound.lean#L33-L36

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7d.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSquareCoefficientLeDivisorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeSq

theorem GlobalTheory.CompanionTheory.HeckeSq.card_divisors_prime_sq {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((p ^ j) ^ 2).divisors.card = 2 * j + 1 := by sorry
