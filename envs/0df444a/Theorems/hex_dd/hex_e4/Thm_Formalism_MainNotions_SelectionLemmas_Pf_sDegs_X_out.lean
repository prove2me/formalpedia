-- Prove2me | Theorems.hex_dd.hex_e4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sDegs_X_out
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sDegs_X_out
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:48:31.268944+00:00
-- url     : https://prove2.me/theorems/dde48684-81f4-5f53-a111-fefa076b5f5e
-- title:
--   Pf: s Degs X out
-- statement:
--   The Pf construction uses the s Degs X out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L44-L53

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_9e.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ValuationLambdaFieldProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sDegs_X_out (LL : Letters ι) (S : Set ι) (j : Fin n) (v : ι × Fin n) (hv : v.1 ∉ S) :
    ∀ k ∈ sDegs LL S j (X v : MvPolynomial (ι × Fin n) R), k ∈ ({0} : Set ℤ) := by sorry
