-- Prove2me | Theorems.hex_e7.hex_1d.Thm_Formalism_MainNotions_StandardLattice_part_five_bound_of_explicit
-- name    : Formalism.MainNotions.StandardLattice.part_five_bound_of_explicit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:48:23.327132+00:00
-- url     : https://prove2.me/theorems/e71df625-f8ce-5b69-a6d2-a6cbcf62269e
-- title:
--   Standard Lattice: part five bound of explicit
-- statement:
--   The Standard Lattice construction uses the part five bound of explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L223-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L223-L233

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal

theorem Formalism.MainNotions.StandardLattice.part_five_bound_of_explicit (D : D7) (sc : Scale) (C0 CY C : ℝ) (h : Conclusion5Sharp D sc C0 CY)
    (hR : ∀ Δ w, DataB D sc C0 Δ w → RowsA D sc CY Δ) (hC : 11 ≤ C) (hC' : 15 + 3 * CY ≤ C) :
    Conclusion5 D sc C0 C := by sorry
