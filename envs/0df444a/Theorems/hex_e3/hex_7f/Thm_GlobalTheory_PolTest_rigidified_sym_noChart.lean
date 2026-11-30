-- Prove2me | Theorems.hex_e3.hex_7f.Thm_GlobalTheory_PolTest_rigidified_sym_noChart
-- name    : GlobalTheory.PolTest.rigidified_sym_noChart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:01:07.102709+00:00
-- url     : https://prove2.me/theorems/e37f8236-1e56-4f39-b163-0cd552fe8d67
-- title:
--   Pol Test: rigidified sym no Chart
-- statement:
--   The Pol Test construction uses the rigidified sym no Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/NotRelAmpleOfNotIsProper.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/NotRelAmpleOfNotIsProper.lean#L27-L31

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperHomOfRelAmple
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_NotRelAmpleOfNotIsProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.Inh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolTest
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]

theorem GlobalTheory.PolTest.rigidified_sym_noChart :
    Rigidified A ⟨PEmpty, PEmpty.elim, fun i => i.elim⟩ ∧
      Out.Sym A ⟨PEmpty, PEmpty.elim, fun i => i.elim⟩ := by sorry
