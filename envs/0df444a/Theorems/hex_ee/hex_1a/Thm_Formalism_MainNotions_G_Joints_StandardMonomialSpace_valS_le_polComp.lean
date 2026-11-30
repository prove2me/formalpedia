-- Prove2me | Theorems.hex_ee.hex_1a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valS_le_polComp
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.valS_le_polComp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:03.663022+00:00
-- url     : https://prove2.me/theorems/ee1ad5eb-b7e7-5c06-ba08-c38938382830
-- title:
--   Standard Monomial Space: val S le pol Comp
-- statement:
--   The Standard Monomial Space construction uses the val S le pol Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L648-L651
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L648-L651

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.valS_le_polComp {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (d : ι → ℕ) (A : MvPolynomial (ι × Fin n) R) : valS LL S A ≤ valS LL S (polComp R n d A) := by sorry
