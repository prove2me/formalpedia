-- Prove2me | Theorems.hex_e3.hex_18.Thm_GlobalTheory_Published_DepthZeroTypeModel_apply_one
-- name    : GlobalTheory.Published.DepthZeroTypeModel.apply_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:28.946472+00:00
-- url     : https://prove2.me/theorems/e318b619-9c3e-553c-95a8-e3afb4823773
-- title:
--   Depth Zero Type Model: apply one
-- statement:
--   The Depth Zero Type Model construction uses the apply one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/RestrictMem.lean#L169-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/RestrictMem.lean#L169-L181

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_13.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TauOneCharacter_88bac91904664109
import Definitions.hex_80.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RestrictMem_e72bf1a192a29d5e
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DepthZeroTypeModel
open GlobalTheory.SerSys.TameGen GlobalTheory.Published.DepthZeroModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {g : ℕ} [Fact g.Prime]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.Published.DepthZeroTypeModel.apply_one (H : DepthZeroTypeInertia) {rc : IrrGL (w.adicCompletion E) → WD h} (hr : IsRec h rc)
    (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) (h1 : ((g : ℕ) : 𝓞 E) ∉ w.asIdeal ^ 2) (h2 : normV w = g ^ 1)
    {a : Weil h →* (w.adicCompletion E)ˣ} (ha : IsLocalArtin h a)
    (red : 𝓞 E →+* ZMod g) (hs : Function.Surjective red) (hker : RingHom.ker red = w.asIdeal) (θ : (ZMod g)ˣ →* ℂˣ)
    (σ : GlobalTheory.SmGL.IrrRep (GL (Fin 1) (w.adicCompletion E)))
    (hI : Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) (tauOne θ)) :
    (rc (cls σ)).mono0 ∧
      ∀ (t : Ine (F := E) A) (x : 𝓞 E) (z : (ZMod g)ˣ), red x = z →
        Valued.v ((a (ineIncl h t) : w.adicCompletion E) - algebraMap E (w.adicCompletion E) (x : E)) < 1 →
        (rc (cls σ)).inePol (AlgEquiv.restrictScalars E (t : G E Ω)) =
          ∏ j ∈ Finset.range 1, (X - C ((θ (z ^ g ^ j) : ℂˣ) : ℂ)) := by sorry
