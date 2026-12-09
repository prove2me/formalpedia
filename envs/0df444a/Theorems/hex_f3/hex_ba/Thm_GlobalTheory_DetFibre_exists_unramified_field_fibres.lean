-- Prove2me | Theorems.hex_f3.hex_ba.Thm_GlobalTheory_DetFibre_exists_unramified_field_fibres
-- name    : GlobalTheory.DetFibre.exists_unramified_field_fibres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:50:09.299893+00:00
-- url     : https://prove2.me/theorems/f3bae3ed-cb86-5b3b-8633-648ebdfbef36
-- title:
--   Det Fibre: exists unramified field fibres
-- statement:
--   The Det Fibre construction uses the exists unramified field fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnramifiedFieldFibres.lean#L327-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnramifiedFieldFibres.lean#L327-L376

import Mathlib
import Definitions.hex_5a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryOfTraceEq
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunction
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_b1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedFunctionFieldOfTorsionDefined
import Definitions.hex_14.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffFieldCurveStatement
import Definitions.hex_ff.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedFieldFibres
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix
open GlobalTheory.CompRat
open GlobalTheory GlobalTheory.DetFibre
set_option maxHeartbeats 1000000

theorem GlobalTheory.DetFibre.exists_unramified_field_fibres (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l l₂ : Level H) (c : Coeff l)
    (n p : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ n) (hMn : Nat.Coprime l.M n) (hM : l₂.M = l.M * n) (hA : l₂.A = 1)
    (hgood : l.GoodAt p) (hcurve : CurveOver H c.F l.M) :
    ∃ (c₁ : Coeff l) (c₂ : Coeff l₂), c₂.F = c₁.F ∧ c.F ≤ c₂.F ∧ CurveOver H c₂.F l₂.M ∧
    (∀ τ : ℂ ≃+* ℂ, (∀ x ∈ c.F, τ x = x) → (∀ x ∈ c₂.F, τ x ∈ c₂.F) ∧
      ∀ O : ValuationSubring ℂ, (p : ℂ) ∈ O.nonunits → (∀ x : ℂ, IsAlgebraic ℚ x → x ∈ O → τ x - x ∈ O.nonunits) →
        ∀ x ∈ c₂.F, τ x = x) ∧
    ∀ (Dw : Datum H) (Xo₂ : Moduli Dw l₂) (V : HSp D) (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)),
    IotaOK Dw V io → 1 ≤ Dw.p + Dw.q → (Dw.p = 0 ∨ Dw.q = 0 ∨ 3 ≤ Dw.p + Dw.q) →
    FnAlgClosed Xo₂ c₂ ∧ ∀ (σ : c₂.F →+* ℂ) (r : ℕ) (hr : V.rank = r) (U : Unf Xo₂ c₂ σ r)
    (dict : GA D V → Σ k, Frame (U.X k).Ψ r) (g : ℕ) (e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin (Dw.mult τ))
    (F : FamilyUnif Xo₂ (σ.comp (IntermediateField.inclusion c₂.le).toRingHom) (fun j => relab c₂ σ (e j).1))
    (ik : U.Comp → Fin F.n) (φ : ∀ k, (F.Di (ik k)).La ≃ₗ[𝓞 D.host.E] (U.X k).Λ)
    (th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ),
    GoodEmb c₂ σ → (∀ k, ModelW V hr (U.X k)) → DictLat U V hr dict io e F ik φ th x₀ →
    (∀ h, (dict h).2 ∈ (U.X (dict h).1).dom) →
    (∀ (A : Type) [Fintype A] [DecidableEq A] (ν : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ → A),
      (∀ u : GA D V, gLat V u = latHat V →
        (∃ w ∈ GlobalTheory.AdLat.hat1 D.host.F (Set.range (algebraMap (𝓞 D.host.E) D.host.E)),
        ((Matrix.GeneralLinearGroup.det (finHom V u) : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ) :
          (Af D.host.F ⊗[D.host.F] D.host.E)) - 1 = (l₂.M : ℕ) • w) →
        ∀ h, ν (Matrix.GeneralLinearGroup.det (finHom V (h * u))) = ν (Matrix.GeneralLinearGroup.det (finHom V h))) →
      (∀ γ ∈ GQ V, ∀ h,
        ν (Matrix.GeneralLinearGroup.det (finHom V (γ * h))) = ν (Matrix.GeneralLinearGroup.det (finHom V h))) →
      ∃ cs : A → Rul Xo₂ c₂, (∀ a, cs a ∈ sec Xo₂ c₂ 0 0) ∧ (∀ a, cs a * cs a = cs a) ∧
        (∀ a b, a ≠ b → cs a * cs b = 0) ∧ ∑ a, cs a = 1 ∧
        ∀ h γ : GA D V, MarkBy U V hr dict io F ik φ h γ → ∀ a,
          rdU U (cs a) (dict h).1 (dict h).2 =
            if ν (Matrix.GeneralLinearGroup.det (finHom V (γ * h))) = a then 1 else 0) ∧
    ∀ xi : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ,
      (∀ u : GA D V, gLat V u = latHat V →
        (∃ w ∈ GlobalTheory.AdLat.hat1 D.host.F (Set.range (algebraMap (𝓞 D.host.E) D.host.E)),
        ((Matrix.GeneralLinearGroup.det (finHom V u) : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ) :
          (Af D.host.F ⊗[D.host.F] D.host.E)) - 1 = (l₂.M : ℕ) • w) →
        xi (Matrix.GeneralLinearGroup.det (finHom V u)) = 1) →
      (∀ γ ∈ GQ V, xi (Matrix.GeneralLinearGroup.det (finHom V γ)) = 1) →
      (∀ h : GA D V, ∃ a : c₂.F, σ a = (xi (Matrix.GeneralLinearGroup.det (finHom V h)) : ℂˣ)) →
      ∃ f ∈ sec Xo₂ c₂ 0 0,
        (∀ m : ℕ, (∀ h : GA D V, xi (Matrix.GeneralLinearGroup.det (finHom V h)) ^ m = 1) → f ^ m = 1) ∧
        ∀ h γ : GA D V, MarkBy U V hr dict io F ik φ h γ →
          rdU U f (dict h).1 (dict h).2 = (xi (Matrix.GeneralLinearGroup.det (finHom V (γ * h))) : ℂˣ) := by sorry
