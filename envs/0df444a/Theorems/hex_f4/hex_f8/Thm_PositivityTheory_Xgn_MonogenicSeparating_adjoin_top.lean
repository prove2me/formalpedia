-- Prove2me | Theorems.hex_f4.hex_f8.Thm_PositivityTheory_Xgn_MonogenicSeparating_adjoin_top
-- name    : PositivityTheory.Xgn.MonogenicSeparating.adjoin_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:20.582303+00:00
-- url     : https://prove2.me/theorems/f4f8b58c-eb74-41c5-85f1-a804fcdb9217
-- title:
--   Monogenic Separating: adjoin top
-- statement:
--   The Monogenic Separating construction uses the adjoin top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L143-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L143-L276

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct

theorem PositivityTheory.Xgn.MonogenicSeparating.adjoin_top {O V R : Type} [CommRing O] [CommRing V] [IsLocalRing V] [CommRing R]
    [Algebra V R] [Module.Finite V R] (c : O →+* V) (φ : O →+* R)
    (hgen : Submodule.span V (Set.range φ) = ⊤) (π : O)
    (hπ0 : c π ∈ IsLocalRing.maximalIdeal V)
    (hsep : ∀ a : O, ∃ h : ℤ[X], aeval a h ∈ (IsLocalRing.maximalIdeal V).comap c ∧
      aeval a (derivative h) ∉ (IsLocalRing.maximalIdeal V).comap c)
    (hπ : ∀ b ∈ (IsLocalRing.maximalIdeal V).comap c, ∃ t,
      t ∉ (IsLocalRing.maximalIdeal V).comap c ∧ π ∣ t * b)
    (hnil : ∀ a, ∃ n, (φ a - algebraMap V R (c a)) ^ n ∈
      (IsLocalRing.maximalIdeal V).map (algebraMap V R)) :
    Algebra.adjoin V {φ π} = ⊤ := by sorry
