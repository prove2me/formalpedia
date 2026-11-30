-- Prove2me | Theorems.hex_fc.hex_47.Thm_Formalism_MainNotions_LiftingTheory_desc_sub
-- name    : Formalism.MainNotions.LiftingTheory.desc_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:01:11.974275+00:00
-- url     : https://prove2.me/theorems/fc478721-7a64-5567-89aa-92ff6a522375
-- title:
--   Lifting Theory: desc sub
-- statement:
--   The Lifting Theory construction uses the desc sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L2056-L2102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L2056-L2102

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.LiftingTheory.desc_sub (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    (H₁ H₂ H₁' H₂' : Type)
    [AddCommGroup H₁] [Module O H₁] [AddCommGroup H₂] [Module O H₂]
    [AddCommGroup H₁'] [Module O H₁'] [AddCommGroup H₂'] [Module O H₂']
    (Hf₁ : Submodule O H₁) (Hf₂ : Submodule O H₂) (Hf₁' : Submodule O H₁') (Hf₂' : Submodule O H₂')
    (h : H₁ →ₗ[O] H₂) (h' : H₁' →ₗ[O] H₂') (res₂ : H₂' →ₗ[O] H₂)
    (cor₁ : H₁ →ₗ[O] H₁') (cor₂ : H₂ →ₗ[O] H₂') (g E : ℕ) (hg : 0 < g)
    (hcr : ∀ x, cor₂ (res₂ x) = (g : O) • x)
    (hnat : ∀ x, h' (cor₁ x) = cor₂ (h x))
    (hres : ∀ x ∈ Hf₂', res₂ x ∈ Hf₂) (hcor : ∀ x ∈ Hf₁, cor₁ x ∈ Hf₁')
    (hE : ∀ κ ∈ Hf₂, ∃ κ₁ ∈ Hf₁, h κ₁ = ((ℓ : O) ^ E) • κ) :
    ∀ κ' ∈ Hf₂', ∃ κ₁' ∈ Hf₁', h' κ₁' = ((ℓ : O) ^ (E + padicValNat ℓ g)) • κ' := by sorry
