-- Prove2me | Theorems.hex_e4.hex_d4.Thm_PositivityTheory_ThKR_lintegral_logCone
-- name    : PositivityTheory.ThKR.lintegral_logCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:25:14.902487+00:00
-- url     : https://prove2.me/theorems/e4d4fae2-3510-5f6d-b427-657ea7ac3b58
-- title:
--   Th KR: lintegral log Cone
-- statement:
--   The Th KR construction uses the lintegral log Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelOfCore.lean#L104-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelOfCore.lean#L104-L139

import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem PositivityTheory.ThKR.lintegral_logCone (F : Type) [Field F] [NumberField F] (n r : ℕ) {c : ℝ} (hc : 0 < c)
    (h : (Fin r → ℝ) → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ s in {s : Fin r → ℝ | (fun i => Real.exp (s i)) ∈ cone r c}, h (fun i => Real.exp (s i)) *
        ENNReal.ofReal (Real.exp (-(2 * (Module.finrank ℚ F : ℝ) * rho2 n s))) =
      ∫⁻ u in cone r c, h u * ENNReal.ofReal ((modulus F n u * ∏ i, u i)⁻¹) := by sorry
