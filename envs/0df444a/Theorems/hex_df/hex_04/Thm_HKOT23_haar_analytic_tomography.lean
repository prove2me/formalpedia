-- Prove2me | Theorems.hex_df.hex_04.Thm_HKOT23_haar_analytic_tomography
-- name    : HKOT23.haar_analytic_tomography
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:34:46.232438+00:00
-- url     : https://prove2.me/theorems/df04c73a-92b4-55c3-bac1-e7f24e235f08
-- title:
--   Analytic tomography guarantee for the Haar-reference measurement experiment
-- statement:
--   For every dimension $d\ge1$, there exists a single map $R:\mathbb C^{d\times d}\to\mathbb C^d$ with the following property. For every Haar basis law $H$, every $m\in\mathbb N$, every $0<\tau\le1$ with
--   $$m\ge16\cdot145920\cdot204\cdot72\,\frac d\tau,$$
--   and every unit vector $u\in\mathbb C^d$, draw $m$ independent measured pairs from the Haar-reference basis law with their conditional Born outcomes. Form $L=\frac{d+1}{m}\sum_tV_te_{J_t}e_{J_t}^*V_t^*-I_d$ and $v=R(L)$. Then
--   $$\Pr\bigl\{\neg(\|v\|=1\ \text{and}\ |\langle u,v\rangle|\ge1-\tau)\bigr\}\le d^{-100}.$$
--
--   This establishes the analytic Haar-reference reconstruction estimate used as a supporting result for HKOT23 Appendix C.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarAnalyticTomography.lean`, lines 9–30 (module `Solutions.HKOT23HaarAnalyticTomography`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_60.hex_55.Thm_HKOT23_source_analytic_tomography
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.haar_analytic_tomography {d : ℕ} (hd : 0 < d) :
    ∃ reconstruct : Matrix (Fin d) (Fin d) ℂ → EuclideanSpace ℂ (Fin d),
      ∀ (H : IncoherentPurity.Adaptive.HaarBasis d) (m : ℕ) (tau : ℝ),
        0 < tau → tau ≤ 1 → 16*145920*204*72*(d:ℝ)/tau ≤ (m:ℝ) →
        ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖=1 →
          (HKOT23.measuredBatchLaw m (HKOT23.haarReferenceLaw H) u).real
            {x | let v := reconstruct (linearEstimate (fun j => (x j).1.val) (fun j => (x j).2))
              ¬ (‖v‖=1 ∧ 1-tau ≤ ‖inner ℂ u v‖)} ≤ 1/(d:ℝ)^100 := by sorry
