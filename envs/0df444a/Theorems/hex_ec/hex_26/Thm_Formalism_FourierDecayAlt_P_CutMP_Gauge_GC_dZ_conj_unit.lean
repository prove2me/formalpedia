-- Prove2me | Theorems.hex_ec.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_dZ_conj_unit
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.dZ_conj_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:10:50.123797+00:00
-- url     : https://prove2.me/theorems/ec26f7c3-790c-59df-b1cf-9de11a4585a2
-- title:
--   GC: d Z conj unit
-- statement:
--   The GC construction uses the d Z conj unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeB.lean#L170-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeB.lean#L170-L204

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.dZ_conj_unit {u : ℂ → ℂ} (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (Ann P))
    (h1 : ∀ ζ ∈ Ann P, ‖u ζ‖ = 1) {ζ : ℂ} (hζ : ζ ∈ Ann P) :
    NF.dZ (fun w => star (u w)) ζ = -(star (u ζ)) ^ 2 * NF.dZ u ζ ∧
      NF.dZb (fun w => star (u w)) ζ = -(star (u ζ)) ^ 2 * NF.dZb u ζ := by sorry
