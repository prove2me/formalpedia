-- Prove2me | Theorems.hex_f4.hex_2d.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radR_smul__c070bbd90320
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radR_smul__c070bbd90320
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:41.502112+00:00
-- url     : https://prove2.me/theorems/f42d2190-cb59-5ec7-9c1f-51c4f3a5ec78
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab rad R smul  c070bbd90320: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab rad R smul  c070bbd90320
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab rad R smul  c070bbd90320 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab rad R smul  c070bbd90320 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadDZCompLeft.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadDZCompLeft.lean#L52-L56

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radR_smul__c070bbd90320 (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (c : ℂ) (F : Q.Fn P.k P.r (Wq →L[ℂ] Wp))
    (x : (Fin P.r → ℂ) × ℂ) :
    NF.radR P.k P.r Bs.z Bs.z' Bs.μsec (c • F) x = c • NF.radR P.k P.r Bs.z Bs.z' Bs.μsec F x := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«LNab».«radR_smul'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_radR_smul__c070bbd90320
