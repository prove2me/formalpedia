-- Prove2me | Theorems.hex_e7.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_barrier_terminal_moments_from_transform
-- name    : LoeffenRenaud2010.Bridges.actual_barrier_terminal_moments_from_transform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:16:59.869487+00:00
-- url     : https://prove2.me/theorems/e7d166bd-2eeb-5f91-a2cb-42133863710a
-- title:
--   The actual barrier survival and deficit moments from its transform
-- statement:
--   Evaluate the stopped terminal transform at zero, then identify the right derivative under the integrable signed terminal reserve.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_barrier_terminal_moments_from_transform {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hτ : Measurable (ruinTime X x D))
    (hY : Measurable (LoeffenRenaud2010.terminalSurplus X x D))
    (hn : ∀ w, ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) P)
    (A B ψ : ℝ → ℝ) (wx wb d zA zB m : ℝ)
    (hψ0 : ψ 0 = 0)
    (hψ : HasDerivWithinAt ψ m (Ici 0) 0)
    (hA : HasDerivWithinAt A zA (Ici 0) 0)
    (hB : HasDerivWithinAt B zB (Ici 0) 0)
    (hF : ∀ θ : ℝ, 0 ≤ θ →
      (∫ w, if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-q*(ruinTime X x D w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w) ∂P) =
        A θ - wx*((q-ψ θ)*wb+θ*B θ)/d) :
    (∫ w, LoeffenRenaud2010.discountedTerminal X q x 1 0 D w ∂P) = A 0 - wx*(q*wb)/d ∧
    (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 D w ∂P) =
      zA - wx*((-m)*wb+B 0)/d := by
  sorry
