-- Prove2me | Theorems.hex_e8.hex_9f.Thm_BookProof_ChapterSirkPerSystemFlowBound_ym_sirk_flow_error_tendsto_zero
-- name    : BookProof.ChapterSirkPerSystemFlowBound.ym_sirk_flow_error_tendsto_zero
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T11:41:38.415298+00:00
-- url     : https://prove2.me/theorems/e89f4c44-ccd0-418e-ac08-c877eed3732f
-- title:
--   `BookProof.ChapterSirkPerSystemFlowBound.ym_sirk_flow_error_tendsto_zero` (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {γ : ℝ} (hγ : 0 < γ) : ∃ (Dom :...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSirkPerSystemFlowBound`.
--
--   `BookProof.ChapterSirkPerSystemFlowBound.ym_sirk_flow_error_tendsto_zero` (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {γ : ℝ} (hγ : 0 < γ) : ∃ (Dom : Submodule ℂ (L2d 99)) (A : Dom →ₗ[ℂ] L2d 99) (R : L2d 99 →L[ℂ] L2d 99), IsPositiveSelfAdjointExtension (ymHamiltonian (coreRepBasis e) fabc) A ∧ IsShiftInvert A γ R ∧ numRange R ⊆ realSegment 0 γ⁻¹ ∧ ∀ (V : ∀ m : ℕ, EuclideanSpace ℂ (Fin m) →L[ℂ] L2d 99) (s : ∀ m : ℕ, RationalScheme (L2d 99) (EuclideanSpace ℂ (Fin m))) (C Dmin h : ℝ), 0 < h → (∀ m, IsSirkScheme R (V m) (realSegment 0 γ⁻¹) C Dmin h m (s m)) → ∀ (flow : L2d 99 →L[ℂ] L2d 99), (∀ m, flow = (s m).psiX) → ∀ v : L2d 99, (∀ m, V m ((V m).adjoint v) = v) → Tendsto (fun m => ‖flow v - sirkApprox (V m) (s m).psiB v‖) atTop (𝓝 0)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSirkPerSystemFlowBound.ym_sirk_flow_error_tendsto_zero`.

-- Generated from ChapterSirkPerSystemFlowBound.lean — theorem BookProof.ChapterSirkPerSystemFlowBound.ym_sirk_flow_error_tendsto_zero
import Definitions.hex_48.hex_aa.Def_ChapterH6
import Definitions.hex_ba.hex_b2.Def_ChapterSirkPerSystem
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_e3.hex_f6.Def_ChapterNavierStokesHashimoto
import Definitions.hex_4f.hex_ee.Def_ChapterNavierStokesDiffHashimoto
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Definitions.hex_58.hex_3f.Def_ChapterNavierStokesLagrangianKatoRellich
import Mathlib
import Definitions.hex_9c.hex_3d.Def_ChapterSirkPerSystemFlowBound
import Definitions.hex_99.hex_7d.Def_ChapterH4
import Definitions.hex_2d.hex_ef.Def_ChapterH9
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_f5.hex_da.Def_ChapterSirkEndToEnd
import Definitions.hex_05.hex_ca.Def_ChapterSirkSpectralGeometry
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.ChapterH4
open BookProof.ChapterH9
open BookProof.HermiteGalerkin
open BookProof.HermiteProductCore
open BookProof.ChapterSirkEndToEnd
open BookProof.ChapterSirkSpectralGeometry
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsHermite
open BookProof.ChapterSirkPerSystemFlowBound


noncomputable section

open Filter Topology


open BookProof.ChapterH4 BookProof.ChapterH6 BookProof.ChapterH9
open BookProof.ChapterSirkEndToEnd BookProof.ChapterSirkSpectralGeometry
open BookProof.ChapterSirkPerSystem
open BookProof.HashimotoShiftInvert BookProof.FarisLavine BookProof.EsaClosure
open BookProof.YangMillsFriedrichs BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.Starobinsky
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow.ThreeComponent
open BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.NSHashimoto
open BookProof.NavierStokesFlow.DiffHashimoto BookProof.NavierStokesFlow.DifferentialL2
open BookProof.NavierStokesFlow.LagrangianEsa BookProof.NavierStokesFlow.LagrangianKatoRellich

variable {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem BookProof.ChapterSirkPerSystemFlowBound.ym_sirk_flow_error_tendsto_zero (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d 99)) (A : Dom →ₗ[ℂ] L2d 99) (R : L2d 99 →L[ℂ] L2d 99),
      IsPositiveSelfAdjointExtension (ymHamiltonian (coreRepBasis e) fabc) A ∧
        IsShiftInvert A γ R ∧ numRange R ⊆ realSegment 0 γ⁻¹ ∧
        ∀ (V : ∀ m : ℕ, EuclideanSpace ℂ (Fin m) →L[ℂ] L2d 99)
          (s : ∀ m : ℕ, RationalScheme (L2d 99) (EuclideanSpace ℂ (Fin m))) (C Dmin h : ℝ),
          0 < h →
          (∀ m, IsSirkScheme R (V m) (realSegment 0 γ⁻¹) C Dmin h m (s m)) →
          ∀ (flow : L2d 99 →L[ℂ] L2d 99), (∀ m, flow = (s m).psiX) →
          ∀ v : L2d 99, (∀ m, V m ((V m).adjoint v) = v) →
            Tendsto (fun m => ‖flow v - sirkApprox (V m) (s m).psiB v‖) atTop (𝓝 0) := by sorry
