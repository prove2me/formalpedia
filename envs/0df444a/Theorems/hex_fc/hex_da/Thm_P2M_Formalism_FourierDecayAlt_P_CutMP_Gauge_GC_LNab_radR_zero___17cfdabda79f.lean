-- Prove2me | Theorems.hex_fc.hex_da.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radR_zero___17cfdabda79f
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radR_zero___17cfdabda79f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:39.473916+00:00
-- url     : https://prove2.me/theorems/fcda1db5-8d22-5507-889d-d4a405c362b4
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab rad R zero   17cfdabda79f: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab rad R zero   17cfdabda79f
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab rad R zero   17cfdabda79f construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab rad R zero   17cfdabda79f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadDZCompLeft.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadDZCompLeft.lean#L58-L61

import Definitions.hex_ba.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocalCut
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Definitions.hex_a3.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadDZCompLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radR_zero___17cfdabda79f (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (x : (Fin P.r → ℂ) × ℂ) :
    NF.radR P.k P.r Bs.z Bs.z' Bs.μsec (0 : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«LNab».«radR_zero''» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radR_zero___17cfdabda79f
