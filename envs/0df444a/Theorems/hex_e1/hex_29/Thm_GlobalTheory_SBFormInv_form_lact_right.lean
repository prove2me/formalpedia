-- Prove2me | Theorems.hex_e1.hex_29.Thm_GlobalTheory_SBFormInv_form_lact_right
-- name    : GlobalTheory.SBFormInv.form_lact_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:11:05.373667+00:00
-- url     : https://prove2.me/theorems/e129c86a-24cf-500e-b522-82193157c963
-- title:
--   SBForm Inv: form lact right
-- statement:
--   The SBForm Inv construction uses the form lact right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LactMemFullRk.lean#L42-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LactMemFullRk.lean#L42-L100

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFullRankModuloTranslates
import Definitions.hex_3c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantFormZeroStatement
import Definitions.hex_4c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBruhatVanishesStatement
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemFullRk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
open GlobalTheory GlobalTheory.SBFormInv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SBFormInv.form_lact_right : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (ν : kˣ →* ℂˣ) (ϖ : kˣ), n < d → GlobalTheory.SplitFlip.IsUnif ϖ → GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν → (∀ m : ℕ, 0 < m → ∀ r : ℝ, ((ν ϖ : ℂ)) ^ m ≠ (r : ℂ)) →
    ∀ Bf : SB (Matrix (Fin n) (Fin d) k) →ₗ[ℂ] SB (Matrix (Fin n) (Fin d) k) →ₗ⋆[ℂ] ℂ,
      (∀ (g : GL (Fin n) k) (Ψ₁ Ψ₁' : SB (Matrix (Fin n) (Fin d) k)) (Ψ₂ : SB (Matrix (Fin n) (Fin d) k)), Ψ₁'.1 = lact ν g Ψ₁.1 → Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂) →
      (∀ h : GL (Fin d) k, ∃ m : ℝ, 0 < m ∧ ∀ (Ψ₁ Ψ₁' : SB (Matrix (Fin n) (Fin d) k)) (Ψ₂ Ψ₂' : SB (Matrix (Fin n) (Fin d) k)),
        Ψ₁'.1 = (fun Y => Ψ₁.1 (Y * h.1)) → Ψ₂'.1 = (fun Y => Ψ₂.1 (Y * h.1)) → (m : ℂ) * Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) →
      ∀ (g : GL (Fin n) k) (Ψ₁ Ψ₂ Ψ₂' : SB (Matrix (Fin n) (Fin d) k)), Ψ₂'.1 = lact ν g Ψ₂.1 → Bf Ψ₁ Ψ₂' = Bf Ψ₁ Ψ₂ := by sorry
