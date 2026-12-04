-- Prove2me | Theorems.hex_fe.hex_0d.Thm_PositivityTheory_ThKEnd_Orth_gen_perp
-- name    : PositivityTheory.ThKEnd.Orth.gen_perp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:04:56.534722+00:00
-- url     : https://prove2.me/theorems/fe0dffb7-64aa-581c-8cad-1a5d0a38b2c5
-- title:
--   Orth: gen perp
-- statement:
--   The Orth construction uses the gen perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/RapidBound.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/RapidBound.lean#L34-L51

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_72.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_RapidBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
variable {G H : Type} [TopologicalSpace G] [TopologicalSpace H] [SecondCountableTopology G] [MeasurableSpace H] [BorelSpace H]
  {ν : Measure H} [IsFiniteMeasure ν] {k : G × H → ℂ}

theorem PositivityTheory.ThKEnd.Orth.gen_perp [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasure μ] (hk : Continuous k) {f : H → ℂ}
    (hf : Continuous f) (hi : ∀ h, Integrable (fun g => k (g, h)) μ) {K : ℝ} (hK : ∀ h, ‖f h‖ * ∫ g, ‖k (g, h)‖ ∂μ ≤ K)
    (z : ∀ g, ∫ h, f h * star (k (g, h)) ∂ν = 0) : ∫ h, (∫ g, k (g, h) ∂μ) * starRingEnd ℂ (f h) ∂ν = 0 := by sorry
