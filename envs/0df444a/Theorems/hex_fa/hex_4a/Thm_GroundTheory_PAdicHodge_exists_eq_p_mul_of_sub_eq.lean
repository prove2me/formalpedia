-- Prove2me | Theorems.hex_fa.hex_4a.Thm_GroundTheory_PAdicHodge_exists_eq_p_mul_of_sub_eq
-- name    : GroundTheory.PAdicHodge.exists_eq_p_mul_of_sub_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:59:05.645963+00:00
-- url     : https://prove2.me/theorems/fa4ab794-e13a-5693-8199-3b121edc41ed
-- title:
--   PAdic Hodge: exists eq p mul of sub eq
-- statement:
--   The PAdic Hodge construction uses the exists eq p mul of sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L132-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L132-L190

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

theorem GroundTheory.PAdicHodge.exists_eq_p_mul_of_sub_eq {R G : Type*} [CommRing R] [Algebra ℚ_[p] R] (f : R →+* R)
    (hf : ∀ q : ℚ_[p], f (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q) (g : G → R →+* R)
    (hg : ∀ σ q, g σ (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q)
    (hgf : ∀ σ x, g σ (f x) = f (g σ x)) {t : R} (ht : f t = (p : R) * t)
    (hper : ∀ μ : R, (∀ σ, g σ μ = μ) → ∃ n d, 0 < d ∧ f^[n + d] μ = f^[n] μ)
    (c : G → ℚ_[p]) {y : R} (hy : ∀ σ, g σ y - y = algebraMap ℚ_[p] R (c σ) * t) :
    ∃ y' : R, f y' = (p : R) * y' ∧ ∀ σ, g σ y' - y' = algebraMap ℚ_[p] R (c σ) * t := by sorry
