-- Prove2me | Theorems.hex_f5.hex_8b.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_twistSub_empty
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.twistSub_empty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:13:54.413109+00:00
-- url     : https://prove2.me/theorems/f58bb349-e247-5bde-8745-0c70de2839fe
-- title:
--   Plane Gram Span: twist Sub empty
-- statement:
--   The Plane Gram Span construction uses the twist Sub empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L309-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L309-L318

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_e8.hex_14.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistSub_empty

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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.twistSub_empty {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (LL : Letters ι) (j : Fin n)
    (F : MvPolynomial (ι × Fin n) R) :
    twistSub LL (∅ : Set ι) j F = MvPolynomial.map (coefL R n) F := by sorry
