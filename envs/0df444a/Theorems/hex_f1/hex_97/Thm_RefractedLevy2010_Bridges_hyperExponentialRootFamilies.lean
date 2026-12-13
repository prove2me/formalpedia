-- Prove2me | Theorems.hex_f1.hex_97.Thm_RefractedLevy2010_Bridges_hyperExponentialRootFamilies
-- name    : RefractedLevy2010.Bridges.hyperExponentialRootFamilies
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:42:40.195178+00:00
-- url     : https://prove2.me/theorems/f1974640-863d-5f96-8d3a-bd7149e2cfec
-- title:
--   Exact paired root families for the hyperexponential exponent
-- statement:
--   Exact paired root families for the hyperexponential exponent.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped BigOperators Topology
noncomputable section

theorem RefractedLevy2010.Bridges.hyperExponentialRootFamilies {n : ℕ} (c l δ q p r : ℝ) (A α : Fin (n+1) → ℝ)
    (hc : δ < c) (hδ : 0 < δ) (hl : 0 < l) (hq : 0 < q)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i) (hsum : ∑ i,A i = 1)
    (hαinj : Function.Injective α) (hp : 0 < p) (hr : 0 < r)
    (hp' : hyperExponent c l A α p = q) (hr' : hyperExponent c l A α r-δ*r = q) :
    let ψ := hyperExponent c l A α
    ∃ θ ρ : Fin (n+2) → ℝ,
      Function.Injective θ ∧ Function.Injective ρ ∧
      θ 0 = p ∧ ρ 0 = r ∧
      (∀ i, i ≠ 0 → θ i < 0 ∧ ρ i < 0) ∧
      (∀ i j, θ i ≠ -α j ∧ ρ i ≠ -α j) ∧
      (∀ i, ψ (θ i) = q ∧ ψ (ρ i) - δ*ρ i = q) ∧
      (∀ i j, θ i ≠ ρ j) ∧
      (∀ t : ℝ, (∀ j, t ≠ -α j) →
        ((ψ t = q ↔ ∃ i, t = θ i) ∧ (ψ t - δ*t = q ↔ ∃ i, t = ρ i))) ∧
      (∀ i, deriv ψ (θ i) ≠ 0 ∧ deriv ψ (ρ i) - δ ≠ 0)  := by sorry
