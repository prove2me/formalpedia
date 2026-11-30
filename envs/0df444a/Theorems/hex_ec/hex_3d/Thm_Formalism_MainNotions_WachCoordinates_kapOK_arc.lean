-- Prove2me | Theorems.hex_ec.hex_3d.Thm_Formalism_MainNotions_WachCoordinates_kapOK_arc
-- name    : Formalism.MainNotions.WachCoordinates.kapOK_arc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:00:44.617936+00:00
-- url     : https://prove2.me/theorems/ec3da2ae-39b3-4b77-8b7f-67a0a80c4b76
-- title:
--   Wach Coordinates: kap OK arc
-- statement:
--   The Wach Coordinates construction uses the kap OK arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L200-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L200-L251

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)

theorem Formalism.MainNotions.WachCoordinates.kapOK_arc (l g G S η h ell L : ℕ) (hG : G ≤ g) (hS : S ≤ g) (hη : η ≤ g) (hgh : g ≤ h)
    (kind : ℕ → Kind) (b : ℕ → ℕ) (hb : ∀ s, kind s ≠ Kind.thin → b s + S ≤ h) (hL : ell ≤ L)
    (t₀ t₁ : ℕ) (ht : ∀ s < ell, s ≠ t₀ → s ≠ t₁ → kind s = Kind.thin) :
    Formalism.ExponentWindows.E.kapExp l (ell - 1) (Formalism.ExponentWindows.E.jumpWindows ell g kind b) ≤ kapPar l g h L ∧
    Formalism.ExponentWindows.E.kapExp l (ell - 1) (Formalism.ExponentWindows.E.wideWindows ell g G S η kind b) ≤ kapPar l g h L := by sorry
