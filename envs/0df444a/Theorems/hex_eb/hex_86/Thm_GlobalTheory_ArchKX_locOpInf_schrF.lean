-- Prove2me | Theorems.hex_eb.hex_86.Thm_GlobalTheory_ArchKX_locOpInf_schrF
-- name    : GlobalTheory.ArchKX.locOpInf_schrF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:38:04.209773+00:00
-- url     : https://prove2.me/theorems/eb86e8ee-f2ce-5eef-999b-1321c53491ae
-- title:
--   Arch KX: loc Op Inf schr F
-- statement:
--   The Arch KX construction uses the loc Op Inf schr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralActsEqVolume.lean#L24-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralActsEqVolume.lean#L24-L78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanWeilOperatorIntertwinesSchroedinger
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationIntegralAction
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralActsEqVolume
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchHeis GlobalTheory.ThK
open scoped Matrix Classical SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchKX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.ArchKX.locOpInf_schrF (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (χX χW : Chr F E) (om : Rep σ X W)
    (hψ : IsStd ψ) (hW : M.IsWeil ψ χX χW om) (g : UA σ X.J) (hg : g ∈ UAt σ X (evI F))
    (hex : ∀ f : SInf F (Fin n × Fin d), ∃ f₁ : SInf F (Fin n × Fin d), Acts (evI F) (om (g, 1)) ⇑f ⇑f₁)
    (v : (Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F))
    (f f₁ : SInf F (Fin n × Fin d)) (hf₁ : ⇑f₁ = schrF (trP F (Fin n × Fin d)) v ⇑f) :
    ⇑(locOpInf (om (g, 1)) f₁) = schrF (trP F (Fin n × Fin d)) (archActX M g v) ⇑(locOpInf (om (g, 1)) f) := by sorry
