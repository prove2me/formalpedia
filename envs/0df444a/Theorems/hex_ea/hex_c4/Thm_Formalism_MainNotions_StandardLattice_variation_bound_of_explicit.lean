-- Prove2me | Theorems.hex_ea.hex_c4.Thm_Formalism_MainNotions_StandardLattice_variation_bound_of_explicit
-- name    : Formalism.MainNotions.StandardLattice.variation_bound_of_explicit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:49:36.863836+00:00
-- url     : https://prove2.me/theorems/eac4742e-3e9c-521d-9c68-7c347d212024
-- title:
--   Standard Lattice: variation bound of explicit
-- statement:
--   The Standard Lattice construction uses the variation bound of explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L271-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L271-L287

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

theorem Formalism.MainNotions.StandardLattice.variation_bound_of_explicit (D : D7) (sc : Scale) (C0 CY C : ℝ) (h : VandermondeVariationExplicitBound D sc C0 CY)
    (hR : ∀ Δ w, DataB D sc C0 Δ w → RowsA D sc CY Δ) (hC : 3 ≤ C) : VandermondeVariationBound D sc C0 C := by sorry
