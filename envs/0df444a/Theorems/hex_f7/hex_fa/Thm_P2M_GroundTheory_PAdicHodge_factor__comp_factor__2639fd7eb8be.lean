-- Prove2me | Theorems.hex_f7.hex_fa.Thm_P2M_GroundTheory_PAdicHodge_factor__comp_factor__2639fd7eb8be
-- name    : P2M_GroundTheory_PAdicHodge_factor__comp_factor__2639fd7eb8be
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:42.853227+00:00
-- url     : https://prove2.me/theorems/f7fa19ae-5eb1-52d2-a621-779bf17dd6ab
-- title:
--   P2 M Ground Theory PAdic Hodge factor  comp factor  2639fd7eb8be: P2 M Ground Theory PAdic Hodge factor  comp factor  2639fd7eb8be
-- statement:
--   The P2 M Ground Theory PAdic Hodge factor  comp factor  2639fd7eb8be construction uses the P2 M Ground Theory PAdic Hodge factor  comp factor  2639fd7eb8be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L77-L83

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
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
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)

theorem P2M_GroundTheory_PAdicHodge_factor__comp_factor__2639fd7eb8be {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right hab) : 𝔹 ⧸ 𝔪 ^ b →ₐ[ℚ_[p]] 𝔹 ⧸ 𝔪 ^ a).comp
      (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right hbc)) =
      Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right (hab.trans hbc)) := by sorry

alias «GroundTheory».«PAdicHodge».«factorₐ_comp_factorₐ» := P2M_GroundTheory_PAdicHodge_factor__comp_factor__2639fd7eb8be
