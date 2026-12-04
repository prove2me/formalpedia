-- Prove2me | Theorems.hex_f2.hex_94.Thm_GlobalTheory_GlobFnsDvrChecks_properness_needed
-- name    : GlobalTheory.GlobFnsDvrChecks.properness_needed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:16:44.655485+00:00
-- url     : https://prove2.me/theorems/f294e3d8-ccc0-552d-8633-45632dcb7afd
-- title:
--   Glob Fns Dvr Checks: properness needed
-- statement:
--   The Glob Fns Dvr Checks construction uses the properness needed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/NotSurjectiveSplitTorus.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/NotSurjectiveSplitTorus.lean#L44-L49

import Mathlib
import Definitions.hex_80.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobFnsDvrPf
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_55.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsUnimodularSolTwoTorsion
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_50.hex_c4.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotSurjectiveSplitTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GlobFnsDvrChecks

theorem GlobalTheory.GlobFnsDvrChecks.properness_needed {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V]
    [IsDomain V] : ∃ t : SAB H (Sp V), ¬ Function.Bijective (powObj t.G 1).hom.appTop.hom := by sorry
