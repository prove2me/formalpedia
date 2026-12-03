-- Prove2me | Theorems.hex_ef.hex_d8.Thm_HKOT23_BHH_safeMixingWindow_frame_factor
-- name    : HKOT23.BHH.safeMixingWindow_frame_factor
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:14.126101+00:00
-- url     : https://prove2.me/theorems/efd884b0-06e1-5159-8269-cde02449465d
-- title:
--   The safe mixing window bounds the frame prefactor by two
-- statement:
--   Let $r\ge1$, let $\ell=\operatorname{safeMixingWindow}(r)=6\lceil\log_2(2r)\rceil$, and let $k\in\mathbb N$ satisfy $\ell-1\le k$. Then
--   $$1+\frac{r^2}{2^k}\le2.$$
--
--   This gives a uniform bound for the Gram-controlled frame prefactor at every chain length admitted by the enlarged mixing window.
-- source:
--   Local proved source: [Solutions/HKOT23BHHSafeOverlap.lean, lines 14–30](/home/krivi/internship/lean/Solutions/HKOT23BHHSafeOverlap.lean:14) (source module Solutions.HKOT23BHHSafeOverlap). Local numerical estimate for the enlarged logarithmic safe mixing window; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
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
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.safeMixingWindow_frame_factor {r : ℕ} (hr : 0 < r) (k : ℕ)
    (hk : HKOT23.BHH.safeMixingWindow r-1 ≤ k) :
    1+(r:ℝ)^2/(2:ℝ)^k ≤ 2 := by sorry
