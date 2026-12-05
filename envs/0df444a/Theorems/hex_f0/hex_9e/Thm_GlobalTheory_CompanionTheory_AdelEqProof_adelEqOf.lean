-- Prove2me | Theorems.hex_f0.hex_9e.Thm_GlobalTheory_CompanionTheory_AdelEqProof_adelEqOf
-- name    : GlobalTheory.CompanionTheory.AdelEqProof.adelEqOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:25:43.688886+00:00
-- url     : https://prove2.me/theorems/f09ea3e3-d0b6-5300-84e2-fa46f0c5b522
-- title:
--   Adel Eq Proof: adel Eq Of
-- statement:
--   The Adel Eq Proof construction uses the adel Eq Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapPFinThetaGL.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapPFinThetaGL.lean#L104-L112

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_87.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPFinThetaGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelEqProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}

theorem GlobalTheory.CompanionTheory.AdelEqProof.adelEqOf : AdelEqOf := by sorry
