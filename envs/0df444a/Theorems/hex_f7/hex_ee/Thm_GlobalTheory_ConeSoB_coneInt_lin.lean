-- Prove2me | Theorems.hex_f7.hex_ee.Thm_GlobalTheory_ConeSoB_coneInt_lin
-- name    : GlobalTheory.ConeSoB.coneInt_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:16:35.99325+00:00
-- url     : https://prove2.me/theorems/f7ee3b5e-a5ce-558a-bc93-7173da68bb91
-- title:
--   Cone So B: cone Int lin
-- statement:
--   The Cone So B construction uses the cone Int lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeIntZero.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeIntZero.lean#L36-L41

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConeSoB
open MeasureTheory Filter
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}
variable (B : Base F E) (M : Model σ X W) (om : Rep σ X W) (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) (K : Subgroup (UA σ X.J))
  (μK : Measure K) (μ : Measure (AE F E)ˣ) (u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)) (ν : Chr F E) (z : ℕ)
variable {B M om e K μK μ u ν z}

theorem GlobalTheory.ConeSoB.coneInt_lin (a b : ℂ) (Φ Ψ : Fn F n d) (k : UA σ X.J) (l : (AE F E)ˣ) (y : Fin n₁ × Fin d₁ → AF F) :
    coneInt B M om e u ν z (a • Φ + b • Ψ) k l y =
      a * coneInt B M om e u ν z Φ k l y + b * coneInt B M om e u ν z Ψ k l y := by sorry
