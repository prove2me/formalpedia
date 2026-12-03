-- Prove2me | Theorems.hex_f7.hex_22.Thm_HKOT23_BHH_pureHaar_tensor_unitary_commutes
-- name    : HKOT23.BHH.pureHaar_tensor_unitary_commutes
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:26.432719+00:00
-- url     : https://prove2.me/theorems/f72285a5-3552-53fc-afed-ddfefe812e7c
-- title:
--   Haar pure-state tensor moments commute with every unitary tensor power
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis in dimension $d$, and let $r\in\mathbb N$. Define $M_r=\int(vv^*)^{\otimes r}\,d\operatorname{pureHaar}(H)(v)$ entrywise. For every $U\in\mathrm U(d)$,
--   $$U^{\otimes r}M_r=M_rU^{\otimes r}.$$
--
--   This unitary invariance is the commutant input in the Schur–Weyl description of Haar pure-state moments.
-- source:
--   Local proved source: [Solutions/HKOT23HaarMomentInvariance.lean, lines 56–81](/home/krivi/internship/lean/Solutions/HKOT23HaarMomentInvariance.lean:56) (source module Solutions.HKOT23HaarMomentInvariance). Local Haar-invariance lemma for the Schur–Weyl moment calculation; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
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
import Theorems.hex_58.hex_ed.Thm_HKOT23_BHH_integral_matrix_sandwich
import Theorems.hex_64.hex_84.Thm_HKOT23_BHH_pureHaar_unitary_invariant
import Theorems.hex_2f.hex_c6.Thm_HKOT23_BHH_unitary_conjugation_fixed_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem HKOT23.BHH.pureHaar_tensor_unitary_commutes {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (U : IncoherentPurity.Adaptive.Unitary d) :
    tensorPower U.val r*HKOT23.BHH.pureHaarTensorMatrix H r=
      HKOT23.BHH.pureHaarTensorMatrix H r*tensorPower U.val r := by sorry
