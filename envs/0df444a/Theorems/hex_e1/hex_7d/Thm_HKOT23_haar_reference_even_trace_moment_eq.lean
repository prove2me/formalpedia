-- Prove2me | Theorems.hex_e1.hex_7d.Thm_HKOT23_haar_reference_even_trace_moment_eq
-- name    : HKOT23.haar_reference_even_trace_moment_eq
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:14:10.90735+00:00
-- url     : https://prove2.me/theorems/e17dcfa0-e3b9-5b12-92b8-09285705bf27
-- title:
--   Haar-basis measured error moments equal uniform-outcome error moments
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis, let $u\in\mathbb C^d$ be a unit vector, and let $m,p\in\mathbb N$ with $m>0$. Put $\rho=uu^*$. For $m$ independent basis/outcome pairs sampled from the Born-weighted law of the reference Haar basis, let $L$ be their linear estimator. For $m$ independent vectors from $\operatorname{uniformLaw}(H,\rho)$, let $\widehat L=\operatorname{prelim}$ be the uniform-outcome estimator. Then
--   $$\mathbb E_{\mathrm{measured}}\operatorname{Re}\operatorname{tr}((\rho-L)^{2p})=\mathbb E_{\mathrm{uniform}}\operatorname{Re}\operatorname{tr}((\widehat L-\rho)^{2p}).$$
--
--   This transports Haar-reference trace moments to the uniform-POVM model used in the concentration proof.
-- source:
--   Local proved source: [Solutions/HKOT23HaarReferenceTraceMoments.lean, lines 12–55](/home/krivi/internship/lean/Solutions/HKOT23HaarReferenceTraceMoments.lean:12) (source module Solutions.HKOT23HaarReferenceTraceMoments). HKOT23 Appendix C, Haar-reference reduction to the GKKT20 uniform-POVM estimator; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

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
import Theorems.hex_99.hex_99.Thm_HKOT23_measuredBatch_haar_column_law
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.haar_reference_even_trace_moment_eq {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (m p : ℕ) (hm : 0 < m) :
    (∫ x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
      (Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^(2*p))).re
        ∂HKOT23.measuredBatchLaw m (HKOT23.haarReferenceLaw H) u) =
    (∫ x, (Matrix.trace ((IncoherentPurity.Adaptive.prelim x-
        Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p))).re
      ∂Measure.pi (fun _ : Fin m => IncoherentPurity.Adaptive.uniformLaw H
        (Matrix.vecMulVec u.ofLp (star u.ofLp)))) := by sorry
