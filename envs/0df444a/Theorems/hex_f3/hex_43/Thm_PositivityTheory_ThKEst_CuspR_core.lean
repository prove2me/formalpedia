-- Prove2me | Theorems.hex_f3.hex_43.Thm_PositivityTheory_ThKEst_CuspR_core
-- name    : PositivityTheory.ThKEst.CuspR.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:54.199964+00:00
-- url     : https://prove2.me/theorems/f34307ea-05fb-5b5e-be11-227b7360f30b
-- title:
--   Cusp R: core
-- statement:
--   The Cusp R construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CuspRapidOf.lean#L294-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CuspRapidOf.lean#L294-L308

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E}
open PositivityTheory.ThKEst.CuspR
open LatticeQuotientMeasure

theorem PositivityTheory.ThKEst.CuspR.core (hS : GlobalTheory.Published.SiegelSetUnitary) (h : IsCMExt F E σ) (hJ : IsHermND σ J)
    (τ : ∀ w : InfinitePlace F, EmbOver E w) (H : Subgroup (GL (Fin n) (AE F E))) (hH : H = HR (AF F) σ J) (f : H → ℂ)
    (h1 : ∀ γ ∈ rat H, ∀ g, f (γ * g) = f g)
    (h2 : ∃ (k : ℕ) (S : Set (H → ℂ)), f ∈ S ∧ ∀ f₁ ∈ S, Continuous f₁ ∧ (∃ C : ℝ, ∀ g, ‖f₁ g‖ ≤ C * (heightGL F g.1 : ℝ) ^ k) ∧
      ∀ γ ∈ lines H, ∃ f₂ ∈ S, ∀ g, HasDerivAt (fun t : ℝ => f₁ (g * γ (Multiplicative.ofAdd t))) (f₂ g) 0)
    (h3 : ∀ (k : ℕ) (γ : Fin k → (Multiplicative ℝ →* H)), (∀ i, γ i ∈ lines H) → ∀ g, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun t : Fin k → ℝ => f (g * (List.ofFn fun i => γ i (Multiplicative.ofAdd (t i))).prod))
    (h4 : ∃ U ∈ 𝓝 (1 : H), ∀ u ∈ U, (∀ w, u.1.1.map (piInf (τ w)) = 1) → ∀ g, f (g * u) = f g)
    (h5 : ∀ (r : ℕ) (C : Matrix (Fin n) (Fin r) E), 0 < r → LinearIndependent E Cᵀ → cT (σ : E →+* E) C * J * C = 0 →
      Van (rat H) (unip H (Submodule.span E (Set.range Cᵀ)) fun z => (cT (σ : E →+* E) C * J) *ᵥ z = 0) f)
    (N : ℕ) : ∃ C : ℝ, ∀ g, ∃ γ ∈ rat H, ‖f g‖ * (heightGL F (γ * g).1 : ℝ) ^ N ≤ C := by sorry
