-- Prove2me | Theorems.hex_f1.hex_4b.Thm_GlobalTheory_CompanionTheory_RelKill_relCup_val
-- name    : GlobalTheory.CompanionTheory.RelKill.relCup_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:59:51.265433+00:00
-- url     : https://prove2.me/theorems/f14b0047-5f90-585e-bc16-3f29720687e5
-- title:
--   Rel Kill: rel Cup val
-- statement:
--   The Rel Kill construction uses the rel Cup val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L47-L49

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}

theorem GlobalTheory.CompanionTheory.RelKill.relCup_val (P : CH.Pairing F₁ F₂ F₃) (W : ObjectProperty C) {Q : ObjectProperty C} (hQ : Cosieve Q)
    {p n m : ℕ} (h : p + n = m) (b : CH.Cn (W.ι ⋙ F₁) p) (x : (RC F₂ W hQ).X n) :
    (relCup P W hQ h b x).1 = (pairU P W).cupC h b x.1 := by sorry
