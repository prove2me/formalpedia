-- Prove2me | Theorems.hex_eb.hex_fb.Thm_HKOT23_BHH_global_moment_invariant_iff_permutationSpan
-- name    : HKOT23.BHH.global_moment_invariant_iff_permutationSpan
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:51.809696+00:00
-- url     : https://prove2.me/theorems/ebfb84c7-4f37-52f9-915d-430db33c5c2d
-- title:
--   Global moment invariants are exactly vectorized permutation operators
-- statement:
--   Let $d,k\in\mathbb N$ and let $x$ be a complex coefficient function on $\operatorname{MomentIndex}(d,k)$. Write $R_{d,k}(U)=\operatorname{unitaryMomentMap}(d,k,U)$ for the unitary moment representation, of tensor order $k+1$, and view $x$ as a Euclidean vector. Then
--   $$[\forall U\in\mathrm U(d),\ R_{d,k}(U)x=x]\quad\Longleftrightarrow\quad x\in\operatorname{permutationMomentSpan}(d,k).$$
--
--   This is the vectorized Schur–Weyl fixed-space characterization needed in the BHH16 ground-space argument.
-- source:
--   Local proved source: [Solutions/HKOT23GlobalMomentInvariantSpan.lean, lines 17–52](/home/krivi/internship/lean/Solutions/HKOT23GlobalMomentInvariantSpan.lean:17) (source module Solutions.HKOT23GlobalMomentInvariantSpan). Local finite-dimensional Schur–Weyl/commutant derivation for BHH16 Lemma 17; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_0d.hex_58.Def_HKOT23Verified_HKOT23GlobalMomentInvariantSpan
import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_13.hex_66.Thm_HKOT23_BHH_permutation_tensorPower_commute
import Theorems.hex_d0.hex_f2.Thm_HKOT23_BHH_unitaryMomentMap_vectorization
import Theorems.hex_2f.hex_c6.Thm_HKOT23_BHH_unitary_conjugation_fixed_iff
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem HKOT23.BHH.global_moment_invariant_iff_permutationSpan (d k : ℕ)
    (x : HKOT23.MomentIndex d k → ℂ) :
    (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      HKOT23.unitaryMomentMap d k U (WithLp.toLp 2 x)=WithLp.toLp 2 x) ↔
        x ∈ HKOT23.BHH.permutationMomentSpan d k := by sorry
