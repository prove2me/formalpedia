-- Prove2me | Theorems.hex_f3.hex_73.Thm_HKOT23_BHH_unitary_tensor_commutes_all_matrices
-- name    : HKOT23.BHH.unitary_tensor_commutes_all_matrices
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:03.253655+00:00
-- url     : https://prove2.me/theorems/f3731f86-fe3d-5287-ad24-8664259820a5
-- title:
--   Commutation with unitary tensor powers extends to all matrices
-- statement:
--   Let $d,r\in\mathbb N$ and let $T$ act on $(\mathbb C^d)^{\otimes r}$. Assume $U^{\otimes r}T=TU^{\otimes r}$ for every $U\in\mathrm U(d)$. Then for every complex $d\times d$ matrix $A$,
--   $$A^{\otimes r}T=TA^{\otimes r}.$$
--
--   This passes from the unitary tensor representation to the full matrix tensor representation in the Schur–Weyl reduction.
-- source:
--   Local Lean source: `Solutions/HKOT23UnitaryTensorMatrixExtension.lean`, lines 57–83 (module `Solutions.HKOT23UnitaryTensorMatrixExtension`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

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
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_a2.hex_e9.Thm_HKOT23_BHH_tensor_pencil_commutation_complexify
import Theorems.hex_43.hex_2e.Thm_HKOT23_BHH_unitary_tensor_commutes_all_diagonal
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem HKOT23.BHH.unitary_tensor_commutes_all_matrices {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,tensorPower U.val r*T=T*tensorPower U.val r)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    tensorPower A r*T=T*tensorPower A r := by sorry
