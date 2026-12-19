-- Prove2me | Theorems.hex_f9.hex_19.Thm_PrimeGap186_trial_distinguished_moment
-- name    : PrimeGap186.trial_distinguished_moment
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:58:44.689185+00:00
-- url     : https://prove2.me/theorems/f9192347-291b-5c1d-a96b-99a519fafdc8
-- title:
--   Distinguished exponent recurrence for angular moments
-- statement:
--   In the angular moment recurrence with any finite grid and any real weights, mark one exponent. By symmetry its coordinate can be fixed and its contribution multiplied by the dimension. The remaining multiset splits between this coordinate and the smaller moment table, retaining repeated exponents.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_distinguished_moment (N d r e : ℕ) (a t : Fin N → ℝ) (s : Multiset ℕ) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    M (d+1) r (e ::ₘ s) = ((d+1 : ℕ) : ℝ) *
      ∑ j : Fin N with j.val ≤ r, a j * t j ^ e *
        (s.antidiagonal.map (fun p =>
          (p.1.map (fun v => t j ^ v)).prod * M d (r - j.val) p.2)).sum := by sorry

end PrimeGap186
