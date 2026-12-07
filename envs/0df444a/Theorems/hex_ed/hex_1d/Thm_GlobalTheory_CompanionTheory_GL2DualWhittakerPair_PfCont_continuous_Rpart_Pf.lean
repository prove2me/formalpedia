-- Prove2me | Theorems.hex_ed.hex_1d.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_PfCont_continuous_Rpart_Pf
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont.continuous_Rpart_Pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:48:55.217576+00:00
-- url     : https://prove2.me/theorems/ed1da9de-76c3-52cd-837d-2681d3372525
-- title:
--   Pf Cont: continuous Rpart Pf
-- statement:
--   The Pf Cont construction uses the continuous Rpart Pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRightPartialFourier.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRightPartialFourier.lean#L17-L35

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_08.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHolomorphyInParameter
import Definitions.hex_ea.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRightPartialFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.PfCont.continuous_Rpart_Pf : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle),
    IsStd ψ → ∀ Φ ∈ LFS.SB F, ∀ h : GL (Fin 2) F,
      Continuous fun z : GL (Fin 2) F => Rpart ψ (Pf Φ h z) := by sorry
