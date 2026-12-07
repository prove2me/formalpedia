-- Prove2me | Theorems.hex_eb.hex_24.Thm_GlobalTheory_LineStabLevi_levi_decomp
-- name    : GlobalTheory.LineStabLevi.levi_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:24.829918+00:00
-- url     : https://prove2.me/theorems/eb24abc7-d0e7-57d0-8478-286001932400
-- title:
--   Line Stab Levi: levi decomp
-- statement:
--   The Line Stab Levi construction uses the levi decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L322-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L322-L384

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}

theorem GlobalTheory.LineStabLevi.levi_decomp {R : Type} [Zero R] (ev : AF F → R) (σ : E →ₐ[F] E) (hσ : ∀ z, σ (σ z) = z) (B : Base F E)
    {V : Spc F E d} {V₁ : Spc F E d₁} {i₀ i₁ r s r₁ s₁ : ℕ} (hV : V.IsHerm σ B r s) (hV₁ : V₁.IsHerm σ B r₁ s₁)
    (hA : H.IsAdapted σ B V V₁ i₀ i₁) (p : UA σ V.J) (hp : p ∈ UAt σ V ev) (t : (AE F E)ˣ)
    (hx : mat p *ᵥ incV F H.x = t.1 • incV F H.x) :
    t ∈ idelesAt E ev ∧ ∃ (n m : UA σ V.J) (g₀ : UA σ V₁.J), n ∈ unip σ V H ∧ n ∈ UAt σ V ev ∧
      IsLevi (W₁ := V₁) H t g₀ m ∧ m ∈ UAt σ V ev ∧ g₀ ∈ UAt σ V₁ ev ∧ p = n * m := by sorry
