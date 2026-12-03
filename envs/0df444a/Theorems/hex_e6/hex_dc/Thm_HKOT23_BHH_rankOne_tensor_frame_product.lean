-- Prove2me | Theorems.hex_e6.hex_dc.Thm_HKOT23_BHH_rankOne_tensor_frame_product
-- name    : HKOT23.BHH.rankOne_tensor_frame_product
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:36.102385+00:00
-- url     : https://prove2.me/theorems/e6dca6d3-0d6f-5231-a97e-a811142325b4
-- title:
--   Expansion of a product of overlapping tensor frames
-- statement:
--   Let $I,J$ be finite sets and $v_j\in\mathbb C^I$ unit vectors. For $n,\ell\in\mathbb N$, put $A_j=|v_j^{\otimes n}\rangle\langle v_j^{\otimes n}|$, $B_j=|v_j^{\otimes\ell}\rangle\langle v_j^{\otimes\ell}|$, and $C_j=|v_j\rangle\langle v_j|$. On the three tensor factors of lengths $n,\ell,1$,
--   $$\left(\sum_j I\otimes B_j\otimes C_j\right)\left(\sum_i A_i\otimes B_i\otimes I-\sum_i A_i\otimes B_i\otimes C_i\right)=\sum_i A_i\otimes\operatorname{overlapResidual}(v,\ell,i).$$
--
--   This exact expansion isolates the overlap residuals before applying weighted-frame norm bounds.
-- source:
--   Local proved source: [Solutions/HKOT23BHHTensorFrameProduct.lean, lines 74–93](/home/krivi/internship/lean/Solutions/HKOT23BHHTensorFrameProduct.lean:74) (source module Solutions.HKOT23BHHTensorFrameProduct). BHH16 Eqs. (73)–(74), exact tensor-frame expansion in checked split coordinates; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
import Theorems.hex_0c.hex_a3.Thm_HKOT23_BHH_overlapResidual_eq_projector_products
import Theorems.hex_48.hex_1f.Thm_HKOT23_BHH_tensor_frame_product_expansion
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.rankOne_tensor_frame_product {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) (hv : ∀ j,‖v j‖=1) (n ell : ℕ) :
    let A := fun j => InnerProductSpace.rankOne ℂ (HKOT23.BHH.tensorVector (v j) n) (HKOT23.BHH.tensorVector (v j) n)
    let B := fun j => InnerProductSpace.rankOne ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v j) ell)
    let C := fun j => InnerProductSpace.rankOne ℂ (v j) (v j)
    (∑ j,TensorProduct.mapL (1:EuclideanSpace ℂ (Fin n → I) →L[ℂ]
        EuclideanSpace ℂ (Fin n → I)) (TensorProduct.mapL (B j) (C j)))*
      ((∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (1:EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)))-
        (∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (C i))))=
      ∑ i,TensorProduct.mapL (A i) (HKOT23.BHH.overlapResidual v ell i) := by sorry
