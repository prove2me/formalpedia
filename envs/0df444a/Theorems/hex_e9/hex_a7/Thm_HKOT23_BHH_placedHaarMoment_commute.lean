-- Prove2me | Theorems.hex_e9.hex_a7.Thm_HKOT23_BHH_placedHaarMoment_commute
-- name    : HKOT23.BHH.placedHaarMoment_commute
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:17.660569+00:00
-- url     : https://prove2.me/theorems/e9a70e12-048a-58be-a3db-8efc8a59f2f3
-- title:
--   Placed Haar moment operators on disjoint edges commute
-- statement:
--   Let $b\ge2$, $k\in\mathbb N$, and let adjacent-edge indices $i,j\in\{0,\ldots,b-2\}$ satisfy $i+1<j$ or $j+1<i$. Let $P_e=\operatorname{placedHaarMoment}(b,e,k)$ be the canonical Haar average of the tensor-order-$(k+1)$ moment representation of the gate embedded at edge $e$. Then
--   $$P_iP_j=P_jP_i.$$
--   The operators act on the original full-chain moment coefficient space.
--
--   This derives the locality needed in the ambient martingale argument from actual gate commutation and Haar integration.
-- source:
--   Local proved source: [Solutions/HKOT23PlacedHaarLocality.lean, theorem at line 62](/home/krivi/internship/lean/Solutions/HKOT23PlacedHaarLocality.lean:62) (source module Solutions.HKOT23PlacedHaarLocality). Local verification that actual disjoint adjacent gates, their moment representations, and their Haar averages commute, supporting the BHH16 nearest-neighbor Hamiltonian construction. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_52.hex_37.Def_HKOT23Verified_HKOT23LocalEmbeddingHom
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_32.hex_ea.Def_HKOT23Verified_HKOT23MomentRepresentationAlgebra
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory QAlgorithms QuantumLTF.Membership
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.placedHaarMoment_commute {b : ℕ} (hb : 2 ≤ b) (i j : Fin (b-1)) (k : ℕ)
    (hij : i.val+1 < j.val ∨ j.val+1 < i.val) :
    HKOT23.BHH.placedHaarMoment hb i k*HKOT23.BHH.placedHaarMoment hb j k=
      HKOT23.BHH.placedHaarMoment hb j k*HKOT23.BHH.placedHaarMoment hb i k := by sorry
