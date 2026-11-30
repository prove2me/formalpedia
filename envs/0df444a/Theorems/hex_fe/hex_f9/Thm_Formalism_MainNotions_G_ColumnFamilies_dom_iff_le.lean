-- Prove2me | Theorems.hex_fe.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_dom_iff_le
-- name    : Formalism.MainNotions.G.ColumnFamilies.dom_iff_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:30:35.204209+00:00
-- url     : https://prove2.me/theorems/fef9102c-d38b-5956-b12a-1d1a0edb809d
-- title:
--   Column Families: dom iff le
-- statement:
--   The Column Families construction uses the dom iff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IndexOffRange.lean#L97-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IndexOffRange.lean#L97-L119

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.dom_iff_le {n : ℕ} (A B : Finset (Fin n)) :
    Formalism.InvariantFactorPaths.GelfandTsetlinBases.Branch.Dom A B ↔ ∀ t : Fin n, (B.filter (· ≤ t)).card ≤ (A.filter (· ≤ t)).card := by sorry
