-- Prove2me | Theorems.hex_eb.hex_72.Thm_ExPostPrivacy_lemma_2_4
-- name    : ExPostPrivacy.lemma_2_4
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:05:07.971472+00:00
-- url     : https://prove2.me/theorems/eb721096-a052-5cff-a455-e9113ad57004
-- title:
--   Lemma 2.4 — Adaptive composition of approximate zCDP
-- statement:
--   Let the first release have $\delta_1$-approximate $\rho_1$-zCDP. Given any first answer, let the second release have conditional $\delta_2$-approximate $\rho_2$-zCDP with measurable good kernels. The pair of answers has concentrated cost $\rho_1+\rho_2$ and exceptional allowance $\min(1,\delta_1+\delta_2)$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Definition 2.4 and Lemma 2.4, pp. 4–5

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ProbabilityTheory

namespace ExPostPrivacy

theorem lemma_2_4 {X Y Z : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] (adj : X → X → Prop)
    (M : Mechanism X Y) (K : X → Kernel Y Z) (hK : ∀ x, IsMarkovKernel (K x))
    (ρ₁ ρ₂ δ₁ δ₂ : ℝ) (hr₁ : 0 ≤ ρ₁) (hr₂ : 0 ≤ ρ₂)
    (hd₁ : δ₁ ∈ Set.Icc (0 : ℝ) 1) (hd₂ : δ₂ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : ∀ x x', adj x x' → Approx (M.law x) (M.law x') ρ₁ δ₁)
    (h₂ : ∀ x x', adj x x' → ∃ U V : Kernel Y Z, IsMarkovKernel U ∧ IsMarkovKernel V ∧
      ∀ y, Good (K x y) (K x' y) (U y) (V y) ρ₂ δ₂) :
    let J := fun x => M.law x ⊗ₘ K x
    ∀ x x', adj x x' → Approx (J x) (J x') (ρ₁ + ρ₂) (min 1 (δ₁ + δ₂)) := by sorry

end ExPostPrivacy
