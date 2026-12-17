-- Prove2me | Theorems.hex_f4.hex_68.Thm_GlobalTheory_FlatClosed_del_dbar_comb
-- name    : GlobalTheory.FlatClosed.del_dbar_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:24.135418+00:00
-- url     : https://prove2.me/theorems/f468a6b9-13f5-5ca3-86e3-5e40ee5cd749
-- title:
--   Flat Closed: del dbar comb
-- statement:
--   The Flat Closed construction uses the del dbar comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L150-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L150-L165

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl riem)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (hermMat eval₂ bas IsType Alt delAt dbarAt dz dzb coefwise)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatClosed
variable {n : ℕ}
variable {g : ℕ}

theorem GlobalTheory.FlatClosed.del_dbar_comb {p q : V n → ℝ} {v : V n} (hp : DifferentiableAt ℝ p v) (hq : DifferentiableAt ℝ q v) :
    DifferentiableAt ℝ (fun u => ((p u : ℂ) - Complex.I * q u) / 2) v ∧ ∀ w,
    GlobalTheory.del (fun u => ((p u : ℂ) - Complex.I * q u) / 2) v w =
      (((fderiv ℝ p v w - fderiv ℝ q v (Complex.I • w) : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ q v w + fderiv ℝ p v (Complex.I • w) : ℝ) : ℂ)) / 4 ∧
    GlobalTheory.dbar (fun u => ((p u : ℂ) - Complex.I * q u) / 2) v w =
      (((fderiv ℝ p v w + fderiv ℝ q v (Complex.I • w) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ p v (Complex.I • w) - fderiv ℝ q v w : ℝ) : ℂ)) / 4 := by sorry
