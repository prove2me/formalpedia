-- Prove2me | Theorems.hex_eb.hex_dc.Thm_GlobalTheory_CompanionTheory_AdelEqProof_cV_conjAd
-- name    : GlobalTheory.CompanionTheory.AdelEqProof.cV_conjAd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:25:01.386018+00:00
-- url     : https://prove2.me/theorems/ebdce4e9-4c01-5ac4-b913-378f1fb1f0d0
-- title:
--   Adel Eq Proof: c V conj Ad
-- statement:
--   The Adel Eq Proof construction uses the c V conj Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapPFinThetaGL.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapPFinThetaGL.lean#L42-L50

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

theorem GlobalTheory.CompanionTheory.AdelEqProof.cV_conjAd (v : InfinitePlace E) (x : Ad E) :
    cV v (conjAd E x) = starRingEnd ℂ (cV v x) := by sorry
