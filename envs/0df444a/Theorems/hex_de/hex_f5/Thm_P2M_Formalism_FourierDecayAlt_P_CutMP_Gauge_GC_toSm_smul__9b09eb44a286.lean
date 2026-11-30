-- Prove2me | Theorems.hex_de.hex_f5.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_toSm_smul__9b09eb44a286
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_toSm_smul__9b09eb44a286
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:41.53313+00:00
-- url     : https://prove2.me/theorems/def5ebff-9fc3-5ce7-81b6-8b87f3aba6f0
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC to Sm smul  9b09eb44a286: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC to Sm smul  9b09eb44a286
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC to Sm smul  9b09eb44a286 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC to Sm smul  9b09eb44a286 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCGenToQQ.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCGenToQQ.lean#L51-L54

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_b2.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntertwinerStructure
import Definitions.hex_1b.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCGenToQQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
  {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_toSm_smul__9b09eb44a286 {u : MA.Qp P.r P.TT → ℂ} (c : ℂ) (hu : u ∈ MA.smSub P.r P.TT) :
    MA.toSm P (c • u) = c • MA.toSm P u := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«toSm_smul'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_toSm_smul__9b09eb44a286
