-- Prove2me | Theorems.hex_ea.hex_f8.Thm_GlobalTheory_ThK_Dbl_pair_ne_zero
-- name    : GlobalTheory.ThK.Dbl.pair_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:12:29.914755+00:00
-- url     : https://prove2.me/theorems/eaf81a22-80ce-50f3-85ac-cc4ddd1f0837
-- title:
--   Dbl: pair ne zero
-- statement:
--   The Dbl construction uses the pair ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BotAsm.lean#L58-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BotAsm.lean#L58-L115

import Mathlib
import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_f0.hex_8b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsHeckeLOfCompleted
import Definitions.hex_46.hex_0b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BotAsm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
variable {Y : Spc F E n} {A : Spc F E m}

theorem GlobalTheory.ThK.Dbl.pair_ne_zero (hH : HgtEx) (hN : NormZeta) (hE : EulerProd) (hM : LocMeas) (hU : LocUnr) (hB : BadFactor) (hI : RealInv)
    (hD : DProd) {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
    {r s r' s' : ℕ} (h : IsPair B M χX χW om r s r' s') (h0 : min r s = 0) (h0' : min r' s' = 0) (hn : 1 ≤ n) (hd : n < d)
    (he : Even d) {T : Finset (Pl F)} (hT : T ⊆ B.P) (uX : UnrOff χX (T : Set (Pl F))) (uW : UnrOff χW (T : Set (Pl F)))
    (ram : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → ¬ UnrAt χW w)
    {P : Type} [AddCommGroup P] [Module ℂ P] [Nontrivial P] {p : SInf F (Fin n × Fin d) →ₗ[ℂ] P} (hp : RealQuot B M om p)
    {Λ : ℂ → ℂ} (l1 : Differentiable ℂ Λ) (l2 : ∀ z : ℂ, 1 < z.re → Λ z = charL χW (∅ : Set (Pl F)) z)
    (l3 : ∀ z : ℤ, -(d : ℤ) ≤ 2 * z → Λ z ≠ 0) : ∃ Φ ∈ PolData B M, M.I om Φ ≠ 0 := by sorry
