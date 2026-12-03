-- Prove2me | Theorems.hex_fc.hex_0f.Thm_HKOT23_BHH_localMomentHamiltonian_kernel_eq_permutationSpan
-- name    : HKOT23.BHH.localMomentHamiltonian_kernel_eq_permutationSpan
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:20:21.312008+00:00
-- url     : https://prove2.me/theorems/fc0f1315-d6e8-591b-be25-120f6a5a4fdf
-- title:
--   The actual local moment Hamiltonian has exactly the permutation ground space
-- statement:
--   Let $b\ge2$ and let $k\ge0$ be a natural number. The kernel of the actual open-chain local moment Hamiltonian on $b$ qubits is exactly the complex span of vectorized permutation operators on $k+1$ tensor copies: $$\ker H_{b,k}=\operatorname{span}_{\mathbb C}\{\operatorname{vec}(V_\pi):\pi\in S_{k+1}\}.$$ Here the moment indices pair the matrix and conjugate-matrix coordinates. Local Haar invariance identifies the kernel with simultaneous invariance under the adjacent two-qubit moment actions; exact nearest-neighbor universality and the locally proved Schur-Weyl commutant theorem give the reverse inclusion. Universality is proved, rather than assumed, in this statement.
-- source:
--   BHH16 Eq. (58) and the permutation-frame estimates (54)-(55): https://arxiv.org/pdf/1208.0692v4. Supporting proof for HKOT23 Appendix C: https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_cf.hex_29.Thm_HKOT23_BHH_adjacentGeneratedGroup_eq_top
import Theorems.hex_4e.hex_80.Thm_HKOT23_BHH_localMomentHamiltonian_kernel_eq_permutationSpan_of_generation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.localMomentHamiltonian_kernel_eq_permutationSpan {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    LinearMap.ker (HKOT23.BHH.localMomentHamiltonian hb k).mulVecLin=HKOT23.BHH.permutationMomentSpan (2^b) k := by sorry
