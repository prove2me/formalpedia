-- Prove2me | Theorems.hex_e1.hex_45.Thm_GlobalTheory_NormalLocal_exists_normal_local
-- name    : GlobalTheory.NormalLocal.exists_normal_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:31:10.113026+00:00
-- url     : https://prove2.me/theorems/e1459619-8076-52fd-94e8-1692a38fa421
-- title:
--   Normal Local: exists normal local
-- statement:
--   The Normal Local construction uses the exists normal local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalLocalDomainOverHenselianPrime.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalLocalDomainOverHenselianPrime.lean#L9-L31

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_88.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalRingOfIsIntegralOfHenselian
import Definitions.hex_29.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalLocalDomainOverHenselianPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormalLocal

theorem GlobalTheory.NormalLocal.exists_normal_local (A : Type) [CommRing A] [HenselianLocalRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsIntegrallyClosed S) (_ : IsLocalRing S) (f : A →+* S),
      f.IsIntegral ∧ RingHom.ker f = 𝔭 := by sorry
