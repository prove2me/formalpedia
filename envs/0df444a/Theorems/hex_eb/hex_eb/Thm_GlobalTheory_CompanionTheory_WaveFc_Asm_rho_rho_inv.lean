-- Prove2me | Theorems.hex_eb.hex_eb.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_rho_rho_inv
-- name    : GlobalTheory.CompanionTheory.WaveFc.Asm.rho_rho_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:28:00.007869+00:00
-- url     : https://prove2.me/theorems/ebebb1a9-b054-5001-b212-900af3d10f4d
-- title:
--   Asm: rho rho inv
-- statement:
--   The Asm construction uses the rho rho inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L134-L136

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
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]

theorem GlobalTheory.CompanionTheory.WaveFc.Asm.rho_rho_inv (E : KMod n) (k : Matrix.unitaryGroup (Fin n) ℂ) (v : E.V) : E.ρ k (E.ρ k⁻¹ v) = v := by sorry
