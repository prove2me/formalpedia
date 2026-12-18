-- Prove2me | Theorems.hex_ea.hex_43.Thm_PositivityTheory_Rg_BcB_F_Choice_StandardSymmetricSums_p4
-- name    : PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums.p4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:30:02.571735+00:00
-- url     : https://prove2.me/theorems/ea43f889-cc82-5190-9fd2-3f549326772e
-- title:
--   Standard Symmetric Sums: p4
-- statement:
--   The Standard Symmetric Sums construction uses the p4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/ValEqCard.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/ValEqCard.lean#L29-L48

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice
open PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums

theorem PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums.p4 {n : ℕ} (x : Fin n → ℤ) (hx : ∀ p q : Fin n, p < q → x q + 2 ≤ x p) (i j : Fin (n / 2)) (hij : i ≠ j) :
    gg x (loF n i) (loF n j) + gg x (loF n i) (hiF n j) + (gg x (hiF n i) (loF n j) + gg x (hiF n i) (hiF n j)) =
      2 * max (lOf x i) (lOf x j) := by sorry
