-- Prove2me | Theorems.hex_fe.hex_98.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_fixed_iff_permutationSpan
-- name    : HKOT23.BHH.canonicalHaarMomentMatrix_fixed_iff_permutationSpan
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:14:36.209084+00:00
-- url     : https://prove2.me/theorems/fe98dc74-498e-524f-92f5-421c085af7fb
-- title:
--   Fixed space of the canonical Haar moment matrix
-- statement:
--   For all natural dimensions $d$, moment indices $k$, and vectors $x$ indexed by the paired moment index set $\mathrm{MomentIndex}(d,k)$, the canonical Haar moment matrix $H_{d,k}$ satisfies
--   $$H_{d,k}x=x\quad\Longleftrightarrow\quad x\in\mathcal P_{d,k},$$
--   where $\mathcal P_{d,k}$ is the linear span of the vectorized permutation operators on $(\mathbb C^d)^{\otimes(k+1)}$. This identifies Haar-invariant moment vectors with the permutation span.
-- source:
--   Local Lean source: `Solutions/HKOT23GlobalHaarProjectionSpan.lean`, lines 10–34 (module `Solutions.HKOT23GlobalHaarProjectionSpan`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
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
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_eb.hex_fb.Thm_HKOT23_BHH_global_moment_invariant_iff_permutationSpan
import Theorems.hex_b2.hex_0c.Thm_HKOT23_BHH_haar_average_fixed_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.canonicalHaarMomentMatrix_fixed_iff_permutationSpan (d k : ℕ)
    (x : HKOT23.MomentIndex d k → ℂ) :
    (HKOT23.BHH.canonicalHaarMomentMatrix d k).mulVec x=x ↔ x ∈ HKOT23.BHH.permutationMomentSpan d k := by sorry
