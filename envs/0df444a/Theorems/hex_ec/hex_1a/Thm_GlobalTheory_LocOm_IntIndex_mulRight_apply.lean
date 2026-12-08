-- Prove2me | Theorems.hex_ec.hex_1a.Thm_GlobalTheory_LocOm_IntIndex_mulRight_apply
-- name    : GlobalTheory.LocOm.IntIndex.mulRight_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:27:39.780242+00:00
-- url     : https://prove2.me/theorems/ec1a3d59-b055-5943-8644-0c345789d51a
-- title:
--   Int Index: mul Right apply
-- statement:
--   The Int Index construction uses the mul Right apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IndexIntegralMatricesInSubstitutionImage.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IndexIntegralMatricesInSubstitutionImage.lean#L19-L23

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndexIntegralMatricesInSubstitutionImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
noncomputable section
open GlobalTheory GlobalTheory.LocOm GlobalTheory.LocOm.IntIndex
variable {K : Type} [Field K] {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

theorem GlobalTheory.LocOm.IntIndex.mulRight_apply (G : Matrix Y' Y' K) (w : Matrix Y Y' K) : mulRight Y G w = w * G := by sorry
