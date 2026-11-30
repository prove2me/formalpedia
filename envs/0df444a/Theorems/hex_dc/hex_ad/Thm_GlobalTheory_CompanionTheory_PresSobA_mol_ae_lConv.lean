-- Prove2me | Theorems.hex_dc.hex_ad.Thm_GlobalTheory_CompanionTheory_PresSobA_mol_ae_lConv
-- name    : GlobalTheory.CompanionTheory.PresSobA.mol_ae_lConv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:49.171603+00:00
-- url     : https://prove2.me/theorems/dcad4034-eeb7-58ea-8835-74f595af6a8d
-- title:
--   Pres Sob A: mol ae l Conv
-- statement:
--   The Pres Sob A construction uses the mol ae l Conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationAeEqConvolution.lean#L14-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationAeEqConvolution.lean#L14-L72

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_c5.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LpIntegralAePointwiseStatement
import Definitions.hex_47.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuousStatement
import Definitions.hex_72.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationAeEqConvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA

theorem GlobalTheory.CompanionTheory.PresSobA.mol_ae_lConv : ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n))
    [μ.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
    Unimod → ∀ φ : Mat n → ℝ, IsTest φ → ∀ x : Lp V 2 μ,
      (fun y : G n => Mol μ φ (⇑x) y.val) =ᵐ[μ] lConv μ V φ x := by sorry
