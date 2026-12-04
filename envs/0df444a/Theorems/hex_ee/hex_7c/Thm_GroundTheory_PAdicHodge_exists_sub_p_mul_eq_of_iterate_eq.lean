-- Prove2me | Theorems.hex_ee.hex_7c.Thm_GroundTheory_PAdicHodge_exists_sub_p_mul_eq_of_iterate_eq
-- name    : GroundTheory.PAdicHodge.exists_sub_p_mul_eq_of_iterate_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:58:53.822933+00:00
-- url     : https://prove2.me/theorems/ee7c0996-b244-58ef-9487-e8f5973415bc
-- title:
--   PAdic Hodge: exists sub p mul eq of iterate eq
-- statement:
--   The PAdic Hodge construction uses the exists sub p mul eq of iterate eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L56-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L56-L109

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]

theorem GroundTheory.PAdicHodge.exists_sub_p_mul_eq_of_iterate_eq {R : Type*} [CommRing R] [Algebra ℚ_[p] R] (f : R →+* R)
    (hf : ∀ q : ℚ_[p], f (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q) {ν : R} {d : ℕ} (hd : 0 < d)
    (hν : f^[d] ν = ν) :
    ∃ a : R, f a - (p : R) * a = ν ∧
      ∀ g : R →+* R, (∀ q : ℚ_[p], g (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q) →
        (∀ x, g (f x) = f (g x)) → g ν = ν → g a = a := by sorry
