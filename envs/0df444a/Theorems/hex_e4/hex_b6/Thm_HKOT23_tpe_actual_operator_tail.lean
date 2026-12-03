-- Prove2me | Theorems.hex_e4.hex_b6.Thm_HKOT23_tpe_actual_operator_tail
-- name    : HKOT23.tpe_actual_operator_tail
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:28:15.703778+00:00
-- url     : https://prove2.me/theorems/e4b60f28-aa3c-5d54-998c-fbcc1c77381e
-- title:
--   An operator-error tail bound with an explicit moment-approximation term
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis, let $\mu$ be a probability measure on $\mathrm U(d)$, and let $u\in\mathbb C^d$ be a unit vector. Let $m,N,p\in\mathbb N$ satisfy $m,N\ge d+1$, $0<p\le N$, and $m\ge145920N$. Suppose $\lambda\in\mathbb R$ bounds $\|M_s(\mu)-M_s(H)\|$ for every natural index $s\le2p$, where $M_s$ has tensor order $s+1$ and $H$ denotes the reference Haar law. For $m$ independent Born-weighted basis/outcome pairs from $\mu$, let $L=(d+1)m^{-1}\sum_tv_tv_t^*-I$, with $v_t$ the measured column. For every $r>0$,
--   $$\mathbb P\{\|uu^*-L\|_{\mathrm{op}}>r\}\le\frac{2d(145920N/m)^p+(d+1+md^2)^{2p}m\sqrt d\,\lambda}{r^{2p}}.$$
--
--   This combines Haar-reference trace moments, moment replacement, and the trace-moment tail inequality for the actual measurement law.
-- source:
--   Local proved source: [Solutions/HKOT23TPEActualTraceBound.lean, lines 51–81](/home/krivi/internship/lean/Solutions/HKOT23TPEActualTraceBound.lean:51) (source module Solutions.HKOT23TPEActualTraceBound). HKOT23 Appendix C actual Born-measurement trace-moment comparison and Markov tail step; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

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
import Theorems.hex_20.hex_50.Thm_HKOT23_TraceMoments_operator_tail_of_integrable_trace_moment
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_42.hex_83.Thm_HKOT23_tpe_actual_even_trace_moment
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.tpe_actual_operator_tail {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : d+1 ≤ m) (hN : d+1 ≤ N) (hp : p ≤ N) (hp0 : 0 < p)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ)) (lam : ℝ)
    (hTPE : ∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam)
    (r : ℝ) (hr : 0 < r) :
    (HKOT23.measuredBatchLaw m μ u).real
      {x | r < ‖Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)‖} ≤
      (2*(d:ℝ)*(145920*(N:ℝ)/(m:ℝ))^p+
        ((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*(Real.sqrt d*lam))/r^(2*p) := by sorry
