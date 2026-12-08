-- Prove2me | Theorems.hex_f4.hex_a1.Thm_GlobalTheory_CompanionTheory_PcNb_nzx_mul_nb
-- name    : GlobalTheory.CompanionTheory.PcNb.nzx_mul_nb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:02:34.171673+00:00
-- url     : https://prove2.me/theorems/f4a18879-6ce0-52dc-bdce-77333f421182
-- title:
--   Pc Nb: nzx mul nb
-- statement:
--   The Pc Nb construction uses the nzx mul nb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialCoefficientUnipotentMean.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialCoefficientUnipotentMean.lean#L13-L22

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_e7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientUnipotentMean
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcNb

theorem GlobalTheory.CompanionTheory.PcNb.nzx_mul_nb {D : D7} {n ρ p : ℕ} {hn : ρ + p = n} (M : Maps D hn) {nb : hermA D n → G D n} (h : IsNMap nb)
    (z : hermA D ρ) (x : Mx D ρ p) (y : hermA D p) :
    M.nzx z 0 * (M.nzx 0 x * nb (bT hn 0 0 y)) = nb (bT hn z x y) := by sorry
