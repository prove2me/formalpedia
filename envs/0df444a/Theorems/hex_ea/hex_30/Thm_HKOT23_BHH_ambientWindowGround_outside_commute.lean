-- Prove2me | Theorems.hex_ea.hex_30.Thm_HKOT23_BHH_ambientWindowGround_outside_commute
-- name    : HKOT23.BHH.ambientWindowGround_outside_commute
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:44.207161+00:00
-- url     : https://prove2.me/theorems/ea3084d5-a559-5c8a-a831-485acb8c5929
-- title:
--   Ambient martingale differences commute with ground projections outside doubled windows
-- statement:
--   Let $N\in\mathbb N$, let $E$ be a finite-dimensional complex inner-product space, and let $P_a:E\to E$ be bounded self-adjoint operators for $a<N$. Assume $P_aP_b=P_bP_a$ whenever $a+1<b$ or $b+1<a$. Let $\ell\ge1$, let $G_n$ be the common fixed-space projection for edges below $n$, and put $D_j=G_j-G_{j+1}$. Let $Q_i$ project onto the common fixed space of $T_i=\{a<N:a<i+1\}$ for $i<2\ell$, and $T_i=\{a<N:a\le i<a+\ell\}$ otherwise. For $i,j<N$ with $j\notin W_{2\ell}(i)=\{a<N:a\le i<a+2\ell\}$,
--   $$D_jQ_i=Q_iD_j.$$
--
--   This derives outside-window ground-space commutation from nesting and disjoint-interaction locality.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientChainWindows.lean, theorem at line 86](/home/krivi/internship/lean/Solutions/HKOT23AmbientChainWindows.lean:86) (source module Solutions.HKOT23AmbientChainWindows). Local boundary-adapted ambient-chain construction for the Nachtergaele martingale method, with doubled overlap width. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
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
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_5d.hex_8d.Thm_HKOT23_BHH_edgeGroundProjection_commute
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem HKOT23.BHH.ambientWindowGround_outside_commute (P : Fin N → E →L[ℂ] E)
    (hP : ∀ j,IsSelfAdjoint (P j)) (ell : ℕ) (hell : 0 < ell)
    (hfar : ∀ a b : Fin N,a.val+1 < b.val ∨ b.val+1 < a.val → P a*P b=P b*P a)
    (i j : Fin N) (hji : j ∉ HKOT23.BHH.backwardWindow N (2*ell) i) :
    HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) j*HKOT23.BHH.ambientWindowGround P ell i=
      HKOT23.BHH.ambientWindowGround P ell i*HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) j := by sorry
