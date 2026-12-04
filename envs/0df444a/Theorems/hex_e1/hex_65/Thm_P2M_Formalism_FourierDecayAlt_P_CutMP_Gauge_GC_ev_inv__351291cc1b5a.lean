-- Prove2me | Theorems.hex_e1.hex_65.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ev_inv__351291cc1b5a
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ev_inv__351291cc1b5a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:09:20.146076+00:00
-- url     : https://prove2.me/theorems/e165c703-9611-5abf-8c4e-87c54ef7617e
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC ev inv  351291cc1b5a: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC ev inv  351291cc1b5a
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC ev inv  351291cc1b5a construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC ev inv  351291cc1b5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeB.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeB.lean#L17-L23

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ev_inv__351291cc1b5a (f : SmQ P.r P.TT) (hf : IsUnit f) (q : Qp P.r P.TT) :
    ((Ring.inverse f : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q = ((f : Qp P.r P.TT → ℂ) q)⁻¹ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«ev_inv'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ev_inv__351291cc1b5a
