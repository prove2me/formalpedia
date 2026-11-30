-- Prove2me | Theorems.hex_de.hex_e0.Thm_GlobalTheory_PowerExamples_pow_unique
-- name    : GlobalTheory.PowerExamples.pow_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:57:41.817024+00:00
-- url     : https://prove2.me/theorems/dee0f390-994d-5a04-b6df-27fdaad0494e
-- title:
--   Power Examples: pow unique
-- statement:
--   The Power Examples construction uses the pow unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UniformisationSurvey/BoxCubicalUnconditional.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UniformisationSurvey/BoxCubicalUnconditional.lean#L30-L40

import Mathlib
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LcgLinCombEqProd
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullGenBoxGen
import Definitions.hex_6c.hex_4f.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_IsIsoPullbackHom
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_BoxCubicalUnconditional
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowerExamples
variable {S : Scheme.{0}}

theorem GlobalTheory.PowerExamples.pow_unique {G₁ G₂ G : Over S} [GrpObj G₁] [GrpObj G₂] [GrpObj G] {j : ℕ}
    (p : IsPowGrp G₁ G j) (q : IsPowGrp G₂ G j) :
    ∃ e : G₁ ≅ G₂, IsMonHom e.hom ∧ ∀ i, e.hom ≫ q.pr i = p.pr i := by sorry
