-- Prove2me | Theorems.hex_eb.hex_62.Thm_UpperTheory_N_closed_of_all
-- name    : UpperTheory.N.closed_of_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:50:00.490083+00:00
-- url     : https://prove2.me/theorems/eb620a0d-0c33-5fdb-81bc-9a3e5614e3c1
-- title:
--   N: closed of all
-- statement:
--   The N construction uses the closed of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ClosedOfAll.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ClosedOfAll.lean#L14-L16

import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicArithmetic_ResidueCharacters_FamilyBoundAtTwoThreeOfLocalBounds
import Definitions.hex_5c.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowTwo
import Definitions.hex_83.hex_5a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowThree
import Definitions.hex_d7.hex_54.Def_Development_AutomorphicArithmetic_ResidueCharacters_ThreeHost
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_7d.hex_1c.Def_Development_AutomorphicArithmetic_ResidueCharacters_ClosedOfAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N

theorem UpperTheory.N.closed_of_all (𝒞 : FamClass) {P : ∀ {eps : ℝ}, FamP eps → ℝ → Prop} (h : ∀ {eps : ℝ} (Fm : FamP eps) (CH : ℝ), P Fm CH) :
    Closed 𝒞 P := by sorry
