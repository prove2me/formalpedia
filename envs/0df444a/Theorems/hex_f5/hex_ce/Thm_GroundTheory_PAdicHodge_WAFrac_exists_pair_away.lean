-- Prove2me | Theorems.hex_f5.hex_ce.Thm_GroundTheory_PAdicHodge_WAFrac_exists_pair_away
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_pair_away
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:34:31.865464+00:00
-- url     : https://prove2.me/theorems/f5ce98db-aa10-5376-b668-221d8f3a9937
-- title:
--   WAFrac: exists pair away
-- statement:
--   The WAFrac construction uses the exists pair away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L130-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L130-L157

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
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
open ACris
open GroundTheory.PAdicHodge.WAFrac
variable {p : ℕ} [hp : Fact p.Prime]
variable {G R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem GroundTheory.PAdicHodge.WAFrac.exists_pair_away (t : R) [IsLocalization.Away t S] (hinj : Function.Injective (algebraMap R S)) (φR : R →+* R) (φS : S →+* S)
    (hφ : ∀ x, φS (algebraMap R S x) = algebraMap R S (φR x)) (gR : G → R →+* R) (gS : G → S →+* S)
    (hg : ∀ σ x, gS σ (algebraMap R S x) = algebraMap R S (gR σ x)) (T : G → R) {a b : S}
    (hb : b ≠ 0) (hφab : φS a * b = (p : S) * a * φS b)
    (hgab : ∀ σ, gS σ a * b - a * gS σ b = algebraMap R S (T σ) * gS σ b * b) :
    ∃ α β : R, β ≠ 0 ∧ φR α * β = (p : R) * α * φR β ∧
      ∀ σ, gR σ α * β - α * gR σ β = T σ * gR σ β * β := by sorry
