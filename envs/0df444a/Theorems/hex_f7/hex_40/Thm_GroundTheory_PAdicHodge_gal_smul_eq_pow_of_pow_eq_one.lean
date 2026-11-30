-- Prove2me | Theorems.hex_f7.hex_40.Thm_GroundTheory_PAdicHodge_gal_smul_eq_pow_of_pow_eq_one
-- name    : GroundTheory.PAdicHodge.gal_smul_eq_pow_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:54:07.949152+00:00
-- url     : https://prove2.me/theorems/f74056e0-26f8-5ca6-b057-898aaa058647
-- title:
--   PAdic Hodge: gal smul eq pow of pow eq one
-- statement:
--   The PAdic Hodge construction uses the gal smul eq pow of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L75-L82

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)

theorem GroundTheory.PAdicHodge.gal_smul_eq_pow_of_pow_eq_one {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (σ : Gal(PadicAlgCl p/L)) {x : ℂ_[p]} {N : ℕ} (hx : x ^ p ^ N = 1) :
    σ • x = x ^ (PadicInt.toZModPow N (cycloChar L σ : ℤ_[p])).val := by sorry
