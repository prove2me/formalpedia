-- Prove2me | Theorems.hex_db.hex_69.Thm_GlobalTheory_T_config_first_eval_char_compat
-- name    : GlobalTheory.T.config_first_eval_char_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:52:04.243988+00:00
-- url     : https://prove2.me/theorems/db69a7ff-90bd-57f3-9399-47e631bb19fe
-- title:
--   T: config first eval char compat
-- statement:
--   The T construction uses the config first eval char compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigFirstEvalCharCompatStatement.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigFirstEvalCharCompatStatement.lean#L13-L21

import Mathlib
import Definitions.hex_88.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigFirstEvalCharCompat
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_8d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigFirstEvalCharCompatStatement
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_first_eval_char_compat : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e' : Fn F (b + 2) (b + 2 + a') →ₗ[ℂ] Fn F b (b + a'),
    (∀ z, ∀ Φ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')), e' (G.M.co.rho B.ψ (incM F H.ι * z * (incM F H'.ι)ᵀ) Φ) = G₁.M.co.rho B.ψ z (e' Φ)) →
    (∀ u ∈ isoA (F := F) H H', ∀ Φ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')), e' (G.M.co.rho B.ψ u Φ) = e' Φ) →
    (∀ y : Fin b × Fin (b + a') → AF F, (LinearMap.proj y : Fn F b (b + a') →ₗ[ℂ] ℂ) ∘ₗ e' ∈ (adeleClass F).adm (Fin (b + 2) × Fin (b + 2 + a'))) →
    ∃ c : ℂ, ∀ Φ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')), e' Φ = c • e Φ := by sorry
