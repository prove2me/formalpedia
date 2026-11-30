-- Prove2me | Theorems.hex_f8.hex_82.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_cls_eq_of_sob
-- name    : GlobalTheory.CompanionTheory.WaveFc.Asm.cls_eq_of_sob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:40.314485+00:00
-- url     : https://prove2.me/theorems/f8820738-6000-53a2-96e1-210ccdec71a7
-- title:
--   Asm: cls eq of sob
-- statement:
--   The Asm construction uses the cls eq of sob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L65-L67

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {μ}

theorem GlobalTheory.CompanionTheory.WaveFc.Asm.cls_eq_of_sob (hC : ClsFacts) (hU : Unimod) {f f' : Mat n → V} (hf : Sob μ f) (hf' : Sob μ f')
    (h : cls μ f = cls μ f') : ∀ g ∈ GLs n, f g = f' g := by sorry
