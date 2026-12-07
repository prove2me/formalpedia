-- Prove2me | Theorems.hex_db.hex_be.Thm_GlobalTheory_UnitaryActionTest_not_isUnitaryAt_scalars
-- name    : GlobalTheory.UnitaryActionTest.not_isUnitaryAt_scalars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:19.184884+00:00
-- url     : https://prove2.me/theorems/dbbe6027-3f97-587c-aa2e-670bec4dbf1c
-- title:
--   Unitary Action Test: not is Unitary At scalars
-- statement:
--   The Unitary Action Test construction uses the not is Unitary At scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/ActsUnitarilyOfClauses.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/ActsUnitarilyOfClauses.lean#L53-L61

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction
import Definitions.hex_e6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarily
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ActsUnitarilyOfClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
open scoped ComplexOrder
open GlobalTheory GlobalTheory.UnitaryActionTest
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.UnitaryActionTest.not_isUnitaryAt_scalars (σ : ℚ →+* ℂ) :
    ¬ IsUnitaryAt lineDatum σ (Representation.ofDistribMulAction ℚ ℚˣ lineDatum.Forms) := by sorry
