-- Prove2me | Theorems.hex_f6.hex_97.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_ownPr_forall
-- name    : Formalism.MainNotions.Gaps.FamilyHypotheses.ownPr_forall
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:58:40.201488+00:00
-- url     : https://prove2.me/theorems/f6978c51-b82b-5676-beb8-a57560a6f67b
-- title:
--   Family Hypotheses: own Pr forall
-- statement:
--   The Family Hypotheses construction uses the own Pr forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L31-L33

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses

theorem Formalism.MainNotions.Gaps.FamilyHypotheses.ownPr_forall (D : D7) (Q : ℕ → Prop) :
    (∀ p, OwnPr D p → Q p) ↔ Q (Formalism.MainNotions.DIV.Cons.po D) ∧ Q (Formalism.MainNotions.DIV.Cons.po2 D) := by sorry
