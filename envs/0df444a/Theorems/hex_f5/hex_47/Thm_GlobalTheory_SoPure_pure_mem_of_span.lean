-- Prove2me | Theorems.hex_f5.hex_47.Thm_GlobalTheory_SoPure_pure_mem_of_span
-- name    : GlobalTheory.SoPure.pure_mem_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:55:42.526541+00:00
-- url     : https://prove2.me/theorems/f547700a-ef54-5c5a-a5d7-d0c559cd0523
-- title:
--   So Pure: pure mem of span
-- statement:
--   The So Pure construction uses the pure mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearUpdate.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearUpdate.lean#L69-L88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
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
open GlobalTheory GlobalTheory.SoPure
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.SoPure.pure_mem_of_span (M : Model σ Y W) (ψ : AddChar (AF F) ℂ) {v : Pl F} (t : E →ₐ[F] Fv F v)
    (hstd : ∀ᶠ w in Filter.cofinite, M.vac w = Set.indicator {x | ∀ i, x i ∈ w.adicCompletionIntegers F} 1)
    (f : SInf F (Fin n × Fin d)) (Q : Submodule ℂ (Fn F n d))
    (hQ : ∀ φ : ∀ w : Pl F, (Fin n × Fin d → Fv F w) → ℂ, (∀ w, φ w ∈ SB _) → (∀ᶠ w in Filter.cofinite, φ w = M.vac w) →
      φ v ∈ M.SoLoc ψ t → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ ∈ Q)
    (φ : ∀ w : Pl F, (Fin n × Fin d → Fv F w) → ℂ) (hSB : ∀ w, φ w ∈ SB _) (hev : ∀ᶠ w in Filter.cofinite, φ w = M.vac w)
    (hv : φ v ∈ Submodule.span ℂ (M.SoLoc ψ t)) : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ ∈ Q := by sorry
