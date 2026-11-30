-- Prove2me | Theorems.hex_f2.hex_e5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DegreeIdentityCharacter_lFunction_one_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter.lFunction_one_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:38:55.209361+00:00
-- url     : https://prove2.me/theorems/f2e56c37-9e58-51cf-8c27-9c2dc77f1839
-- title:
--   Degree Identity Character: l Function one ne zero
-- statement:
--   The Degree Identity Character construction uses the l Function one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DegreeIdentityCharacter.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DegreeIdentityCharacter.lean#L36-L40

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9e.hex_e7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DegreeIdentityCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter.lFunction_one_ne_zero (H : Host E) :
    haveI : NeZero H.d := ⟨H.d_prime.ne_zero⟩
    (hostChar H).LFunction 1 ≠ 0 := by sorry
