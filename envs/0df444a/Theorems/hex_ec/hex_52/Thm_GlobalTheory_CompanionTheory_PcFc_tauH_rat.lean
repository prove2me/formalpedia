-- Prove2me | Theorems.hex_ec.hex_52.Thm_GlobalTheory_CompanionTheory_PcFc_tauH_rat
-- name    : GlobalTheory.CompanionTheory.PcFc.tauH_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:09:53.410481+00:00
-- url     : https://prove2.me/theorems/ec5230b4-d903-5bfb-aee5-3631779d2ba2
-- title:
--   Pc Fc: tau H rat
-- statement:
--   The Pc Fc construction uses the tau H rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierCoefficientConjugation.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierCoefficientConjugation.lean#L72-L75

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_ed.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierCoefficientConjugation
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc GlobalTheory.CompanionTheory.FourierN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcFc
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.PcFc.tauH_rat (a : GL (Fin n) D.host.E) (b : hermA D n) : tauH a b ∈ ratHerm D n ↔ b ∈ ratHerm D n := by sorry
