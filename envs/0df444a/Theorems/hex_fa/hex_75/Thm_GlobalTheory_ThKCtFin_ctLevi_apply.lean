-- Prove2me | Theorems.hex_fa.hex_75.Thm_GlobalTheory_ThKCtFin_ctLevi_apply
-- name    : GlobalTheory.ThKCtFin.ctLevi_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:44:04.650872+00:00
-- url     : https://prove2.me/theorems/fa75febd-ff95-5f20-bd2f-5c9dc8a0617e
-- title:
--   Th KCt Fin: ct Levi apply
-- statement:
--   The Th KCt Fin construction uses the ct Levi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLeviLeviElt.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLeviLeviElt.lean#L32-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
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
open GlobalTheory GlobalTheory.ThKCtFin
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKCtFin.ctLevi_apply {σ : E →ₐ[F] E} {d d₁ : ℕ} (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁)
    (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')) (f : UA σ W.J → ℂ) (h : UA σ W.J) (t : (AE F E)ˣ) :
    ctLevi σ W W₁ H' μ 𝓕 f h t = ∫ u in 𝓕, f (u.1 * (leviElt σ W W₁ H' t * h)) ∂μ := by sorry
