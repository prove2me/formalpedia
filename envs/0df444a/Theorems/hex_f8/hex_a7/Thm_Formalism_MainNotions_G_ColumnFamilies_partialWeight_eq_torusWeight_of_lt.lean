-- Prove2me | Theorems.hex_f8.hex_a7.Thm_Formalism_MainNotions_G_ColumnFamilies_partialWeight_eq_torusWeight_of_lt
-- name    : Formalism.MainNotions.G.ColumnFamilies.partialWeight_eq_torusWeight_of_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:54.055817+00:00
-- url     : https://prove2.me/theorems/f8a76a15-70b5-5074-a770-7c10433825f7
-- title:
--   Column Families: partial Weight eq torus Weight of lt
-- statement:
--   The Column Families construction uses the partial Weight eq torus Weight of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L46-L50

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {L : Type} [CommRing L] {n : ℕ}

theorem Formalism.MainNotions.G.ColumnFamilies.partialWeight_eq_torusWeight_of_lt (isVec : ℕ → Bool) (i : ℕ) {e : ℕ × Fin n →₀ ℕ} (h : ∀ x ∈ e.support, x.1 < i) :
    Finsupp.weight (wtI isVec i) e = Finsupp.weight (torusW isVec) e := by sorry
