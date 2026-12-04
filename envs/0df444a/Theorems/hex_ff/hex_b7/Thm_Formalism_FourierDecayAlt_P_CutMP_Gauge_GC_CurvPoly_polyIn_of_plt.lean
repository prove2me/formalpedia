-- Prove2me | Theorems.hex_ff.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_polyIn_of_plt
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.polyIn_of_plt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:49.131154+00:00
-- url     : https://prove2.me/theorems/ffb733e5-0f3a-513c-af6d-6eff6cb0ff0b
-- title:
--   Curv Poly: poly In of plt
-- statement:
--   The Curv Poly construction uses the poly In of plt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L71-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L71-L71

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
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.polyIn_of_plt {f : ℂ → R} {d : ℕ} (h : PLT (d + 1) f) : MAx3.G.PolyIn f d := by sorry
