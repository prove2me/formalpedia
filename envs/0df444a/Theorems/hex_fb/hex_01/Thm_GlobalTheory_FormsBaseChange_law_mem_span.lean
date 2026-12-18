-- Prove2me | Theorems.hex_fb.hex_01.Thm_GlobalTheory_FormsBaseChange_law_mem_span
-- name    : GlobalTheory.FormsBaseChange.law_mem_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:41:33.240916+00:00
-- url     : https://prove2.me/theorems/fb01f143-efed-50b7-8a12-252e317f54be
-- title:
--   Forms Base Change: law mem span
-- statement:
--   The Forms Base Change construction uses the law mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaSeriesIntegralFormsEqSpanDedekindCoefRing.lean#L125-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaSeriesIntegralFormsEqSpanDedekindCoefRing.lean#L125-L174

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_a2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentComplexOfSubfieldCoeffLatticeStatement
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicLatticeFgAndSpansValueSpace
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_60.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralFormsEqSpanDedekindCoefRing
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.PlaceRead
open GlobalTheory.HeightCounting.Up (PrN)
open GlobalTheory GlobalTheory.FormsBaseChange
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {R O : Subring ℂ}

theorem GlobalTheory.FormsBaseChange.law_mem_span [IsDedekindDomain R] {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W)
    (J : Subgroup G) (χ : J →* ℂˣ) (hχ : ∀ k, ((χ k : ℂˣ) : ℂ) ∈ R) (C : G → Submodule R W) (hfg : ∀ g, (C g).FG)
    (hact : ∀ (γ : Γ) (g : G) (k : J), ∀ P ∈ C g, ρ γ P ∈ C (ι γ * g * k)) (hM : Indep (Submodule.pi Set.univ C))
    {I : Type} [Finite I] (y : I → G) (hy : ∀ g, ∃ (c : I) (γ : Γ) (k : J), g = ι γ * y c * k) {f : G → W}
    (hf : f ∈ lawForms ι ρ J χ) (hv : ∀ g, f g ∈ Submodule.span O (C g : Set W)) :
    f ∈ Submodule.span O {F | F ∈ lawForms ι ρ J χ ∧ ∀ g, F g ∈ C g} := by sorry
