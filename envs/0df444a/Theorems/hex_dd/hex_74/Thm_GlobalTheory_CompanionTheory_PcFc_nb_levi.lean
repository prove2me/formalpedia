-- Prove2me | Theorems.hex_dd.hex_74.Thm_GlobalTheory_CompanionTheory_PcFc_nb_levi
-- name    : GlobalTheory.CompanionTheory.PcFc.nb_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:04:40.653948+00:00
-- url     : https://prove2.me/theorems/dd74df98-262f-5b72-959d-211bb5a9bd75
-- title:
--   Pc Fc: nb levi
-- statement:
--   The Pc Fc construction uses the nb levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierCoefficientConjugation.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierCoefficientConjugation.lean#L102-L109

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

theorem GlobalTheory.CompanionTheory.PcFc.nb_levi {nb : hermA D n → G D n} (hnb : IsNMap nb) (a : GL (Fin n) D.host.E) {q : G D n}
    (hq : mat q = blk4 (rat a.1) 0 0 (adj (rat (a⁻¹).1))) (b : hermA D n) : nb b * q = q * nb (tauH a b) := by sorry
