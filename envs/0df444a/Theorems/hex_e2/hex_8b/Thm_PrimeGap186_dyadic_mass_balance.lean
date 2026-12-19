-- Prove2me | Theorems.hex_e2.hex_8b.Thm_PrimeGap186_dyadic_mass_balance
-- name    : PrimeGap186.dyadic_mass_balance
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:11:42.661662+00:00
-- url     : https://prove2.me/theorems/e28b20b3-f037-5460-aa8b-566b94590ee2
-- title:
--   From single dyadic band balances to the full truncated first moment
-- statement:
--   Let a finite measure on fragment configurations be supported almost everywhere on configurations assigning all mass to positive locations and none above $kh\le 1$. For a threshold x, let L be the mass above a dyadic cutoff divided by h on the event that the total in mesh units is below x. Let R be the length in mesh units available above the same cutoff for inserting one fragment below both the cap and the residual threshold. If the integrated increments agree at every dyadic step, then the full truncated first moment equals the integrated residual length. No integrability of the unrestricted total is assumed.
-- source:
--   Size-biased identity subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/1b36fce0-d734-5300-84cd-2033e5e71404 . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem dyadic_mass_balance (μ : Measure (FiniteMeasure ℝ)) [IsFiniteMeasure μ]
    (h k x : ℝ) (hh : 0 < h) (hk : 0 ≤ k) (hc : k*h ≤ 1) (hx : 0 < x)
    (hs : ∀ᵐ (a : FiniteMeasure ℝ) ∂μ, (a : Measure ℝ) (Set.Ioi 0) = (a : Measure ℝ) Set.univ)
    (ht : ∀ᵐ (a : FiniteMeasure ℝ) ∂μ, (a : Measure ℝ) (Set.Ioi (k*h)) = 0) :
    let T := fun a : FiniteMeasure ℝ => (a.mass:ℝ)/h
    let L := fun (n : ℕ) (a : FiniteMeasure ℝ) =>
      if T a < x then ((a : Measure ℝ) (Set.Ioi ((1/2:ℝ)^n))).toReal / h else 0
    let R := fun (n : ℕ) (a : FiniteMeasure ℝ) =>
      max (min k (max (x - T a) 0) - (1/2:ℝ)^n / h) 0
    (∀ n : ℕ, (∫ a, L (n+1) a - L n a ∂μ) = ∫ a, R (n+1) a - R n a ∂μ) →
      (∫ a, (if T a < x then T a else 0) ∂μ) =
      ∫ a, min k (max (x - T a) 0) ∂μ := by sorry

end PrimeGap186
