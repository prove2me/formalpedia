-- Prove2me | Theorems.hex_f3.hex_c9.Thm_GroundTheory_PAdicHodge_ACris_eq_zero_of_p_pow_mul_phiPlus_eq
-- name    : GroundTheory.PAdicHodge.ACris.eq_zero_of_p_pow_mul_phiPlus_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:07:11.047875+00:00
-- url     : https://prove2.me/theorems/f3c9abc8-4b88-5b1a-9ae8-c6fc019398ab
-- title:
--   ACris: eq zero of p pow mul phi Plus eq
-- statement:
--   The ACris construction uses the eq zero of p pow mul phi Plus eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqFixed.lean#L275-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqFixed.lean#L275-L292

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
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
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.eq_zero_of_p_pow_mul_phiPlus_eq {y : BCrisPlus ℂ_[p] p} {m : ℕ} (hm : 1 ≤ m)
    (hy : (p : BCrisPlus ℂ_[p] p) ^ m * phiPlus ℂ_[p] p y = y) : y = 0 := by sorry
