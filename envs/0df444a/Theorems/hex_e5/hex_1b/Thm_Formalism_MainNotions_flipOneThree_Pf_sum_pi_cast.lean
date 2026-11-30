-- Prove2me | Theorems.hex_e5.hex_1b.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_pi_cast
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_pi_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:03:19.26433+00:00
-- url     : https://prove2.me/theorems/e51b4e7d-ef9f-5c85-90b2-c2f86bd016c5
-- title:
--   Pf: sum pi cast
-- statement:
--   The Pf construction uses the sum pi cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean#L23-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean#L23-L53

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.sum_pi_cast {ι : Type} [Fintype ι] [DecidableEq ι] (lo hi : ℕ) (g : (ι → ℤ) → ℝ) :
    ∑ aa ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (lo : ℤ) (hi : ℤ)), g aa =
      ∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc lo hi), g (fun s => (A s : ℤ)) := by sorry
