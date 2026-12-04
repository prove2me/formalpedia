-- Prove2me | Theorems.hex_fb.hex_9a.Thm_GlobalTheory_PlaceTensor_SplitProduct_isPure_of_facts
-- name    : GlobalTheory.PlaceTensor.SplitProduct.isPure_of_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:54:06.648484+00:00
-- url     : https://prove2.me/theorems/fb9aaea5-8b6f-56e7-b42c-44d7aefa473a
-- title:
--   Split Product: is Pure of facts
-- statement:
--   The Split Product construction uses the is Pure of facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean#L129-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean#L129-L381

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.SplitProduct
variable {D : D7}
set_option maxHeartbeats 2000000

theorem GlobalTheory.PlaceTensor.SplitProduct.isPure_of_facts (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D)
    (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
    (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T))
    (hpure0 : IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ (fun _ => f₀) f₀)
    (hheis : ∀ (x : Place D → WO S T → ℂ) (f : WO S T → ℂ), IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x f →
      ∀ w : WO S T, IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ (fun p => heisO ψ S T (wAt p w) (x p)) (heisO ψ S T w f))
    (hlin : ∀ (x y z : Place D → WO S T → ℂ) (f g : WO S T → ℂ) (q : Place D) (c : ℂ),
      IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x f → IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ y g → (∀ p, p ≠ q → y p = x p) →
      (∀ p, p ≠ q → z p = x p) → z q = c • x q + y q → IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ z (c • f + g))
    (hwave : ∀ a : AE D, a * a = a → a * cA D a = 0 → infPart D a = 0 →
      (∀ x y : WO S T, IsHalf a x → IsHalf (cA D a) y → ∀ (Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)),
        IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm →
        Tm (wave ψ S T (latO S T ΛS ΛT fun _ => True) a x y) = heisO ψ S T y (heisO ψ S T x f₀)) ∧
      ∀ Φ, IsSBHalf a (latO S T ΛS ΛT fun _ => True) Φ →
        Φ ∈ Submodule.span ℂ {G | ∃ x y : WO S T, IsHalf a x ∧ IsHalf (cA D a) y ∧
          G = wave ψ S T (latO S T ΛS ΛT fun _ => True) a x y})
    (ι : Type) (s : Finset ι) (v : ι → FinPl D) (a : ι → AE D)
    (ha : ∀ i ∈ s, IsSplitIdem D (a i) ∧ a i + cA D (a i) = idem D (.inl (v i))) (hv : Set.InjOn v s)
    (Φ : ι → WO S T → ℂ) (hΦ : ∀ i ∈ s, IsSBHalf (a i) (latO S T ΛS ΛT fun _ => True) (Φ i))
    (x : Place D → WO S T → ℂ) (f Ψ : WO S T → ℂ)
    (hx : ∀ i ∈ s, IsThetaAt ψ (symplO S T) (heisO ψ S T) (a i) (latO S T ΛS ΛT fun _ => True) 1 f₀ (Φ i)
      (x (.inl (v i))))
    (hxo : ∀ p, (∀ i ∈ s, p ≠ .inl (v i)) → x p = f₀)
    (hΨ1 : ∀ t, IsHalf (∑ i ∈ s, a i) t → Ψ t = ∏ i ∈ s, Φ i (a i • t))
    (hΨ0 : ∀ t, ¬ IsHalf (∑ i ∈ s, a i) t → Ψ t = 0)
    (hf : IsThetaAt ψ (symplO S T) (heisO ψ S T) (∑ i ∈ s, a i) (latO S T ΛS ΛT fun _ => True) 1 f₀ Ψ f) :
    IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x f := by sorry
