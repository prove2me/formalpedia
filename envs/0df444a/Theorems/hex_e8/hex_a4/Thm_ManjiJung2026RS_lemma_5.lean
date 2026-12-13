-- Prove2me | Theorems.hex_e8.hex_a4.Thm_ManjiJung2026RS_lemma_5
-- name    : ManjiJung2026RS.lemma_5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:23.816636+00:00
-- url     : https://prove2.me/theorems/e8a4a510-81d5-5757-a0de-fd0660859512
-- title:
--   Lemma 5: derivative and boundary values of the branch 1 phase
-- statement:
--   β_1(θ) = arg(e^{iθ} - (2cos θ + √(2cos 2θ))) has derivative 1 - 2cos θ/√(2cos 2θ) on (0, π/4), tends to π as θ tends to 0 from above, and equals 3π/4 at π/4.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Lemma 5

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem lemma_5 :
    (∀ θ ∈ Set.Ioo 0 (Real.pi / 4), HasDerivAt (fun θ : ℝ => Complex.arg
      (Complex.exp (θ * Complex.I) -
        ((2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)))
      (1 - 2 * Real.cos θ / Real.sqrt (2 * Real.cos (2 * θ))) θ) ∧
    Filter.Tendsto (fun θ : ℝ => Complex.arg (Complex.exp (θ * Complex.I) -
      ((2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) ∧
    Complex.arg (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) -
      ((2 * Real.cos (Real.pi / 4) + Real.sqrt (2 * Real.cos (2 * (Real.pi / 4))) : ℝ) : ℂ)) =
      3 * Real.pi / 4 := by
  sorry

end ManjiJung2026RS
