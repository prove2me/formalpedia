-- Prove2me | Theorems.hex_e1.hex_e3.Thm_GlobalTheory_CompanionTheory_PcFc_exists_bound_of_isPer
-- name    : GlobalTheory.CompanionTheory.PcFc.exists_bound_of_isPer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:34:27.825161+00:00
-- url     : https://prove2.me/theorems/e1e31301-14e8-58c6-b16f-c8b533e96c21
-- title:
--   Pc Fc: exists bound of is Per
-- statement:
--   The Pc Fc construction uses the exists bound of is Per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPartialFourierMean.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPartialFourierMean.lean#L37-L44

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_fb.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPartialFourierMean
import Theorems.hex_fb.hex_ca.Thm_GlobalTheory_CompanionTheory_PcB_chz_norm
import Theorems.hex_96.hex_7c.Thm_GlobalTheory_CompanionTheory_PcB_continuous_chz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcFc
open GlobalTheory.CompanionTheory.PcB (chz_norm continuous_chz)
variable {D : D7} {n ρ p : ℕ}

theorem GlobalTheory.CompanionTheory.PcFc.exists_bound_of_isPer (Φ : hermA D n → ℂ) (hΦ : Continuous Φ) (hper : IsPer Φ) :
    ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B := by sorry
