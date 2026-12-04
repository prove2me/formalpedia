-- Prove2me | Theorems.hex_f6.hex_ba.Thm_Tw_VacIndic_acts_indicator
-- name    : Tw.VacIndic.acts_indicator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:42:45.887152+00:00
-- url     : https://prove2.me/theorems/f6baa633-5a1a-50cd-8a56-8be3edb9f95b
-- title:
--   Vac Indic: acts indicator
-- statement:
--   The Vac Indic construction uses the acts indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/EventuallySelfDualLatticeIndicatorIsVacuum.lean#L202-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/EventuallySelfDualLatticeIndicatorIsVacuum.lean#L202-L237

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_63.hex_f1.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_bd.hex_91.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_EventuallySelfDualLatticeIndicatorIsVacuum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Filter Topology
open Tw Tw.VacIndic
open _root_.GlobalTheory
variable {F : Type} [Field F] [NumberField F]

theorem Tw.VacIndic.acts_indicator {κ : Type} [Fintype κ] {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F}
    (d : Darboux B κ) (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) (γ : W)
    (hψ : ∀ c ∈ v.adicCompletionIntegers F, psiLoc ψ v c = 1)
    (h2 : algebraMap F (Fv F v) (1 / 2) ∈ v.adicCompletionIntegers F)
    (ha1 : ∀ k, At (evFin F v) ((d.e γ).1 k)) (ha2 : ∀ k, At (evFin F v) ((d.e γ).2 k))
    (hi1 : ∀ k, evFin F v ((d.e γ).1 k) ∈ v.adicCompletionIntegers F)
    (hi2 : ∀ k, evFin F v ((d.e γ).2 k) ∈ v.adicCompletionIntegers F) :
    Acts (evFin F v) (d.rho ψ γ) (Set.indicator {x : κ → Fv F v | ∀ k, x k ∈ v.adicCompletionIntegers F} 1)
      (Set.indicator {x : κ → Fv F v | ∀ k, x k ∈ v.adicCompletionIntegers F} 1) := by sorry
