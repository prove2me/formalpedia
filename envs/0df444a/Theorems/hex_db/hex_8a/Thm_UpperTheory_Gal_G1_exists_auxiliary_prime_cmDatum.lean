-- Prove2me | Theorems.hex_db.hex_8a.Thm_UpperTheory_Gal_G1_exists_auxiliary_prime_cmDatum
-- name    : UpperTheory.Gal.G1.exists_auxiliary_prime_cmDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:35.690324+00:00
-- url     : https://prove2.me/theorems/db8a0a4b-0b39-5e27-bd2a-570c215239d6
-- title:
--   G1: exists auxiliary prime cm Datum
-- statement:
--   The G1 construction uses the exists auxiliary prime cm Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PAuxPrime.lean#L32-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PAuxPrime.lean#L32-L65

import Mathlib
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_AuxiliaryInertOddPrime
import Definitions.hex_0a.hex_58.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PAuxPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1 UpperTheory.Gal.Int.Geo GlobalTheory.CongL
open scoped TensorProduct

theorem UpperTheory.Gal.G1.exists_auxiliary_prime_cmDatum :
    AuxiliaryInertOddPrime := by sorry
