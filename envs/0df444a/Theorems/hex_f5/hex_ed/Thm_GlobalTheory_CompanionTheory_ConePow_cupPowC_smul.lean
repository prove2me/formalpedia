-- Prove2me | Theorems.hex_f5.hex_ed.Thm_GlobalTheory_CompanionTheory_ConePow_cupPowC_smul
-- name    : GlobalTheory.CompanionTheory.ConePow.cupPowC_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:40:14.355584+00:00
-- url     : https://prove2.me/theorems/f5ed3506-8da3-5cd5-8dd2-9eae14dea056
-- title:
--   Cone Pow: cup Pow C smul
-- statement:
--   The Cone Pow construction uses the cup Pow C smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupPowerSmul.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupPowerSmul.lean#L9-L16

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_2a.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupPowerSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConePow

theorem GlobalTheory.CompanionTheory.ConePow.cupPowC_smul {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R)
    (z : CH.Cn (CH.modF A) 2) (a : R) (k : ℕ) : cupPowC A (a • z) k = a ^ k • cupPowC A z k := by sorry
