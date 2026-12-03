-- Prove2me | Theorems.hex_fb.hex_a5.Thm_HKOT23_BHH_permutation_split_frame_product_norm
-- name    : HKOT23.BHH.permutation_split_frame_product_norm
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:08.571007+00:00
-- url     : https://prove2.me/theorems/fba56ca0-af35-553b-aa9d-9f587f64086a
-- title:
--   The split permutation-frame product is small
-- statement:
--   Let $d\ge1$ and $r,n,\ell\in\mathbb N$ satisfy $r^2\le d^n$ and $r^2\le d^\ell$. Put $v_\pi=\operatorname{permutationVector}(d,r,\pi)$ and, on blocks of lengths $n,\ell,1$, set $A_\pi=|v_\pi^{\otimes n}\rangle\langle v_\pi^{\otimes n}|$, $B_\pi=|v_\pi^{\otimes\ell}\rangle\langle v_\pi^{\otimes\ell}|$, $C_\pi=|v_\pi\rangle\langle v_\pi|$. Define $X=\sum_\pi I\otimes B_\pi\otimes C_\pi$, $Y=\sum_\pi A_\pi\otimes B_\pi\otimes I$, and $Z=\sum_\pi A_\pi\otimes B_\pi\otimes C_\pi$. Then
--   $$\|X(Y-Z)\|\le\left(1+\frac{r^2}{d^n}\right)\frac{r^2}{d^\ell}.$$
--
--   This is the concrete frame estimate that precedes replacement by ground-space projections.
-- source:
--   Local proved source: [Solutions/HKOT23BHHSplitFrameMixing.lean, lines 68–95](/home/krivi/internship/lean/Solutions/HKOT23BHHSplitFrameMixing.lean:68) (source module Solutions.HKOT23BHHSplitFrameMixing). BHH16 Eq. (73), with the direct ell-power overlap-residual estimate; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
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
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
import Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_a4.hex_95.Thm_HKOT23_BHH_permutation_overlapResidual_norm_le
import Theorems.hex_e6.hex_dc.Thm_HKOT23_BHH_rankOne_tensor_frame_product
import Theorems.hex_d1.hex_55.Thm_HKOT23_BHH_tensor_weighted_frame_norm_of_gram_error
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete

theorem HKOT23.BHH.permutation_split_frame_product_norm {d : ℕ} (hd : 0 < d)
    (r n ell : ℕ) (hn : (r:ℝ)^2 ≤ (d:ℝ)^n) (hell : (r:ℝ)^2 ≤ (d:ℝ)^ell) :
    ‖HKOT23.BHH.splitLocalFrame (HKOT23.BHH.permutationVector d r) n ell*
      (HKOT23.BHH.splitPrefixFrame (HKOT23.BHH.permutationVector d r) n ell-
        HKOT23.BHH.splitGlobalFrame (HKOT23.BHH.permutationVector d r) n ell)‖ ≤
      (1+(r:ℝ)^2/(d:ℝ)^n)*((r:ℝ)^2/(d:ℝ)^ell) := by sorry
