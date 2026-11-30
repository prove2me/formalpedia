-- Prove2me | Theorems.hex_fd.hex_bc.Thm_GlobalTheory_DetCondCheck_detCond_of_not_isSquare
-- name    : GlobalTheory.DetCondCheck.detCond_of_not_isSquare
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:01.972633+00:00
-- url     : https://prove2.me/theorems/fdbc9352-d04c-5d38-979a-017616f0e136
-- title:
--   Det Cond Check: det Cond of not is Square
-- statement:
--   The Det Cond Check construction uses the det Cond of not is Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L38-L41

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetCondCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.DetCondCheck.detCond_of_not_isSquare {H : Host E} (D : Datum H) {S : Scheme.{0}} {G : Over S} [GrpObj G]
    (a : OAct (𝓞 E) G) {k : Type} [Field k] (hk : ¬ IsSquare (-(H.d : k))) (t : Sp k ⟶ S) (ρ : k) :
    DetCond D a t ρ := by sorry
