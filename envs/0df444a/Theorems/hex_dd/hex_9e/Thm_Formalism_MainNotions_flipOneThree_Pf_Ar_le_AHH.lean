-- Prove2me | Theorems.hex_dd.hex_9e.Thm_Formalism_MainNotions_flipOneThree_Pf_Ar_le_AHH
-- name    : Formalism.MainNotions.flipOneThree.Pf.Ar_le_AHH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:12.661435+00:00
-- url     : https://prove2.me/theorems/dd9ee91d-42b6-55c2-8d3b-704d1d143832
-- title:
--   Pf: Ar le AHH
-- statement:
--   The Pf construction uses the Ar le AHH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeMapsOfFunctorComparison.lean#L29-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeMapsOfFunctorComparison.lean#L29-L82

import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_c2.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeMapsOfFunctorComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.Ar_le_AHH {n' : ℕ} (m : ℕ) (hm : 1 ≤ m) (TT : Finset (Fin n')) (A B j : TT → ℕ) :
    Ar 1 (flatW m (fun s => A s - j s) (fun s => B s - j s)) ≤ AHH TT (ex A) (ex B) := by sorry
