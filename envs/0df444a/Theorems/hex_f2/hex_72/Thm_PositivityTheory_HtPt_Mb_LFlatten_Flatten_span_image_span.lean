-- Prove2me | Theorems.hex_f2.hex_72.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_span_image_span
-- name    : PositivityTheory.HtPt.Mb.LFlatten.Flatten.span_image_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:51:29.4418+00:00
-- url     : https://prove2.me/theorems/f2720dd8-bc3c-4cf5-a66f-f4384c17625f
-- title:
--   Flatten: span image span
-- statement:
--   The Flatten construction uses the span image span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLFlatten.lean#L96-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLFlatten.lean#L96-L115

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
variable {Ω' : Type} [Field Ω'] {F : Type} [AddCommGroup F] [Module Ω' F]

theorem PositivityTheory.HtPt.Mb.LFlatten.Flatten.span_image_span (i : Ω →+* Ω') (j : E →+ F) (hj : ∀ (a : Ω) (e : E), j (a • e) = i a • j e)
    (A₀ : Subring Ω) (A : Subring Ω') (hA : ∀ a ∈ A₀, i a ∈ A) (S : Set E) :
    Submodule.span A (j '' ((Submodule.span A₀ S : Submodule A₀ E) : Set E)) = Submodule.span A (j '' S) := by sorry
