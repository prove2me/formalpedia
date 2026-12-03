-- Prove2me | Theorems.hex_ee.hex_1b.Thm_HKOT23_BHH_localGroundProjection_eq_Haar
-- name    : HKOT23.BHH.localGroundProjection_eq_Haar
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:22:02.37421+00:00
-- url     : https://prove2.me/theorems/ee1b8ae6-9cd5-5c2c-bb81-651579265619
-- title:
--   The actual spectral ground projector equals the global Haar moment operator
-- statement:
--   For every chain length $b\ge2$ and moment index $k\ge0$, let $G_{b,k}=I-\operatorname{supp}(H_{b,k})$ be the spectral projector onto the kernel of the actual local moment Hamiltonian. Then $$G_{b,k}=\int_{U(2^b)} U^{\otimes(k+1)}\otimes\overline U^{\otimes(k+1)}\,d\mu_{\mathrm{Haar}}(U),$$ written in the fixed paired moment coordinates. Both operators are Hermitian idempotents with the same permutation-span range. Equality therefore follows from uniqueness of the orthogonal projection. The statement is exact and contains no spectral-gap hypothesis.
-- source:
--   BHH16 Eq. (58) and the permutation-frame estimates (54)-(55): https://arxiv.org/pdf/1208.0692v4. Supporting proof for HKOT23 Appendix C: https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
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
import Theorems.hex_3b.hex_d5.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_range_permutationSpan
import Theorems.hex_4d.hex_b4.Thm_HKOT23_BHH_hermitian_projection_eq_of_range_eq
import Theorems.hex_fc.hex_0f.Thm_HKOT23_BHH_localMomentHamiltonian_kernel_eq_permutationSpan
import Theorems.hex_5b.hex_44.Thm_HKOT23_BHH_spectralComplement_range
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.localGroundProjection_eq_Haar {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    HKOT23.BHH.localGroundProjection hb k=HKOT23.BHH.canonicalHaarMomentMatrix (2^b) k := by sorry
