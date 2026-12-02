-- Prove2me | Theorems.hex_ea.hex_dd.Thm_HKOT23_BHH_single_overlap_term_not_squared
-- name    : HKOT23.BHH.single_overlap_term_not_squared
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:24.055155+00:00
-- url     : https://prove2.me/theorems/eadd38cf-cf49-5525-884f-bca2439c95c6
-- title:
--   A single overlap term need not satisfy a squared-coefficient bound
-- statement:
--   Let $E,F$ be complex inner-product spaces, let $u,v\in E$ be unit vectors with $\langle u,v\rangle=1/2$, and let $U,V\in F$ be unit vectors. For every real $a$ with $0<a\le1/2$,
--   $$\left\|a\bigl(|U\rangle\langle V|\otimes[|u\rangle\langle u|(I-|v\rangle\langle v|)]\bigr)\right\|>a^2.$$
--   The tensor product denotes the induced continuous operator on the tensor product of the spaces.
--
--   This checks that an individual overlap term cannot in general be bounded by squaring its scalar coefficient, motivating the direct overlap estimate.
-- source:
--   Local proved source: [Solutions/HKOT23BHHOverlapCheck.lean, lines 9–62](/home/krivi/internship/lean/Solutions/HKOT23BHHOverlapCheck.lean:9) (source module Solutions.HKOT23BHHOverlapCheck). Local check of an individual overlap term relevant to BHH16 Eq. (74) and the printed second line of (76); BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace

theorem HKOT23.BHH.single_overlap_term_not_squared {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : inner ℂ u v=(1/2:ℂ))
    (U V : F) (hU : ‖U‖=1) (hV : ‖V‖=1)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1/2) :
    ¬ ‖(a:ℂ) • TensorProduct.mapL (rankOne ℂ U V)
      (rankOne ℂ u u*(1-rankOne ℂ v v))‖ ≤ a^2 := by sorry
