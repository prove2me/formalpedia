-- Prove2me | Theorems.hex_fd.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_ml_expand
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.ml_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:42.041778+00:00
-- url     : https://prove2.me/theorems/fd791cf5-fc78-5464-8631-d8a5e923e941
-- title:
--   Curv Poly: ml expand
-- statement:
--   The Curv Poly construction uses the ml expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L132-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L132-L141

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.ml_expand (u : ℂ) : d.L.m0 u * d.L.l0 u =
    u ^ 2 • (d.L.ζ * d.L.GGi * (d.L.ζb * d.L.GGi)) +
      u • (d.L.nabs * (d.L.ζb * d.L.GGi) + d.L.ζ * d.L.GGi * d.L.nab) +
      (d.L.nabs * d.L.nab + (1 / 2 : ℂ) • (d.L.nabs * (d.L.ζb * d.L.GGi)) - (1 / 2 : ℂ) • (d.L.ζ * d.L.GGi * d.L.nab) -
        (1 / 4 : ℂ) • (d.L.ζ * d.L.GGi * (d.L.ζb * d.L.GGi))) := by sorry
