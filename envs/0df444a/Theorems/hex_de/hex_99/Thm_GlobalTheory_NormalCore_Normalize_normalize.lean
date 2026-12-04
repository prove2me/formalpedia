-- Prove2me | Theorems.hex_de.hex_99.Thm_GlobalTheory_NormalCore_Normalize_normalize
-- name    : GlobalTheory.NormalCore.Normalize.normalize
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:58:43.700394+00:00
-- url     : https://prove2.me/theorems/de99c974-e636-5d55-ba77-9d94364b6b9a
-- title:
--   Normalize: normalize
-- statement:
--   The Normalize construction uses the normalize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L76-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L76-L222

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.Normalize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.Normalize.normalize (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (i₀ : Fin n) (j₀ : Fin d) (ϖ : kˣ) (hϖ : IsUnif ϖ) (p₁ p₂ : Matrix (Fin n) (Fin d) k)
    (hp₁ : ∀ i j, valuation k (p₁ i j) ≤ 1) (hr : ∀ j, p₁ i₀ j = if j = j₀ then 1 else 0)
    (hc : ∀ i, i ≠ i₀ → p₁ i j₀ = 0) (hp₂ : ∀ i, p₂ i j₀ = 0)
    (hS : ∃ S : Matrix (Fin d) (Fin n) k, (∀ j i, valuation k (S j i) ≤ 1) ∧ (∀ i, S j₀ i = 0) ∧ p₂ * S = 1) :
    ∀ Z₁ ∈ box ϖ p₁ (fun _ => 1), ∀ Z₂ ∈ box ϖ p₂ (fun _ => 1), ∃ (g : GL (Fin n) k) (h : GL (Fin d) k),
      (∀ i j, valuation k (g.1 i j) ≤ 1) ∧ (∀ i j, valuation k ((g⁻¹).1 i j) ≤ 1) ∧
      (∀ i j, valuation k (h.1 i j) ≤ 1) ∧ (∀ i j, valuation k ((h⁻¹).1 i j) ≤ 1) ∧
      (∀ i j, valuation k (((g.1)ᵀ * Z₁ * h.1) i j) ≤ 1) ∧
      (∀ j, ((g.1)ᵀ * Z₁ * h.1) i₀ j = if j = j₀ then 1 else 0) ∧
      (∀ i, i ≠ i₀ → ((g.1)ᵀ * Z₁ * h.1) i j₀ = 0) ∧ (∀ i, (Z₂ * h.1) i j₀ = 0) ∧
      ∃ S' : Matrix (Fin d) (Fin n) k, (∀ j i, valuation k (S' j i) ≤ 1) ∧ (∀ i, S' j₀ i = 0) ∧
        Z₂ * h.1 * S' = 1 := by sorry
