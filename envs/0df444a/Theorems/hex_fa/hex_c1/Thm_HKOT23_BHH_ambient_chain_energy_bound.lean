-- Prove2me | Theorems.hex_fa.hex_c1.Thm_HKOT23_BHH_ambient_chain_energy_bound
-- name    : HKOT23.BHH.ambient_chain_energy_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:49.849177+00:00
-- url     : https://prove2.me/theorems/fac176cf-2fe9-550d-a805-967752273d9d
-- title:
--   A conditional energy criterion on one fixed ambient chain space
-- statement:
--   Let $E$ be a finite-dimensional complex inner-product space and $P_j:E\to E$, $j<N$, orthogonal projections satisfying $P_aP_b=P_bP_a$ whenever $a+1<b$ or $b+1<a$. Let $\ell\ge1$ and $\varepsilon,\gamma\ge0$ satisfy $\varepsilon\sqrt{2\ell}\le1$. Let $G_n$ project onto the common fixed space of edges below $n$, and put $D_i=G_i-G_{i+1}$. Set $T_i=\{j<N:j<i+1\}$ for $i<2\ell$, and $T_i=\{j<N:j\le i<j+\ell\}$ otherwise; let $Q_i$ be the common fixed-space projection for $T_i$. Suppose $x\in E$ satisfies $G_Nx=0$,
--   $$\|Q_iD_ix\|\le\varepsilon\|D_ix\|\quad(2\ell\le i<N),\qquad\gamma\|(I-Q_i)x\|^2\le\sum_{j\in T_i}\|(I-P_j)x\|^2\quad(i<N).$$
--   Then
--   $$\frac\gamma{2\ell}(1-\varepsilon\sqrt{2\ell})^2\|x\|^2\le\operatorname{Re}\left\langle x,\left(\sum_{j<N}(I-P_j)\right)x\right\rangle.$$
--
--   Boundary mixing, nesting, locality of ground projections, and energy overlap are derived. Late-window mixing and local gap comparisons remain explicit hypotheses.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientEnergy.lean, theorem at line 33](/home/krivi/internship/lean/Solutions/HKOT23AmbientEnergy.lean:33) (source module Solutions.HKOT23AmbientEnergy). Local conditional ambient-space form of the Nachtergaele finite-chain energy criterion used in the BHH16 gap program. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
import Theorems.hex_1d.hex_1d.Thm_HKOT23_BHH_ambientWindowGround_boundary
import Theorems.hex_ea.hex_30.Thm_HKOT23_BHH_ambientWindowGround_outside_commute
import Theorems.hex_bf.hex_54.Thm_HKOT23_BHH_consecutive_window_gap_bound
import Theorems.hex_1c.hex_99.Thm_HKOT23_BHH_martingaleEdgeSet_energy_overlap
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.ambient_chain_energy_bound {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Fin N → E →L[ℂ] E) (hP : ∀ j,IsStarProjection (P j))
    (hfar : ∀ a b : Fin N,a.val+1 < b.val ∨ b.val+1 < a.val → P a*P b=P b*P a)
    (ell : ℕ) (hell : 0 < ell) (eps gamma : ℝ)
    (heps : 0 ≤ eps) (hgamma : 0 ≤ gamma)
    (hsmall : eps*Real.sqrt (2*ell:ℕ) ≤ 1) (x : E)
    (hx : HKOT23.BHH.ambientPrefixGround P N x=0)
    (hmix : ∀ i : Fin N,2*ell ≤ i.val →
      ‖HKOT23.BHH.ambientWindowGround P ell i (HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) i x)‖ ≤
        eps*‖HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) i x‖)
    (hlocal : ∀ i : Fin N,gamma*‖(1-HKOT23.BHH.ambientWindowGround P ell i) x‖^2 ≤
      ∑ j ∈ HKOT23.BHH.martingaleEdgeSet N ell i,‖(1-P j) x‖^2) :
    gamma/(2*ell:ℕ)*(1-eps*Real.sqrt (2*ell:ℕ))^2*‖x‖^2 ≤
      (inner ℂ x ((∑ j,(1-P j)) x)).re := by sorry
