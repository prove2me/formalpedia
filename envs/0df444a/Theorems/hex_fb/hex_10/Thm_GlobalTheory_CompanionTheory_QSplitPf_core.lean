-- Prove2me | Theorems.hex_fb.hex_10.Thm_GlobalTheory_CompanionTheory_QSplitPf_core
-- name    : GlobalTheory.CompanionTheory.QSplitPf.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:37:45.341577+00:00
-- url     : https://prove2.me/theorems/fb10fbaf-5a27-56b8-ab0a-766d6ee8fd36
-- title:
--   QSplit Pf: core
-- statement:
--   The QSplit Pf construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L309-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L309-L365

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QSplitPf

theorem GlobalTheory.CompanionTheory.QSplitPf.core (hQ : QIndep) {G A B : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSingletonClass G] [Group A] [MeasurableSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ]
    (α : Measure A) [SFinite α] (β : Measure B) [β.IsHaarMeasure] [SFinite β] (e : G →* A × B) (he : Measurable e)
    (hmap : μ.map e = α.prod β) (Γ : Subgroup G) [Countable Γ] (Γ' K U : Subgroup B)
    (hΓ : Γ.map ((MonoidHom.snd A B).comp e) = Γ') (hinj : ∀ γ ∈ Γ, (e γ).2 = 1 → γ = 1)
    (hKo : IsOpen (K : Set B)) (hKc : IsCompact (K : Set B)) (hUo : IsOpen (U : Set B))
    (F₁ : A → ℂ) (F₂ : B → ℂ) (hF₁ : Measurable F₁) (hl₁ : ∀ γ ∈ Γ, ∀ x, F₁ ((e γ).1 * x) = F₁ x)
    (hl₂ : ∀ γ ∈ Γ', ∀ y, F₂ (γ * y) = F₂ y) (hr₂ : ∀ u ∈ U, ∀ y, F₂ (y * u) = F₂ y)
    (hS : {q : DoubleCoset.Quotient (Γ' : Set B) (K : Set B) | ∃ k ∈ K, F₂ (Quotient.out q * k) ≠ 0}.Finite)
    (hfin : ∀ x : B, Finite (Γ' ⊓ K.map (MulAut.conj x).toMonoidHom : Subgroup B)) :
    PositivityTheory.Rg.Tf.Loc.quotIntegral μ Γ Measure.count (fun x => F₁ (e x).1 * F₂ (e x).2) =
      (β.real K : ℂ) * (∫ x, F₁ x ∂α) * dcSum Γ' K F₂ := by sorry
