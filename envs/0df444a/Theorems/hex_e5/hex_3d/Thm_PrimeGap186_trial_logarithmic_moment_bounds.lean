-- Prove2me | Theorems.hex_e5.hex_3d.Thm_PrimeGap186_trial_logarithmic_moment_bounds
-- name    : PrimeGap186.trial_logarithmic_moment_bounds
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:39:29.26263+00:00
-- url     : https://prove2.me/theorems/e53d9989-6644-59d7-8154-e147b1bd6b8e
-- title:
--   Numerical energy bounds from explicit logarithmic cell integrals and angular convolutions
-- statement:
--   Exhibit nonnegative lower and upper tables enclosing the explicit scalar logarithmic cell integrals, scaled by the mesh width, for all three energy cutoffs. The two tables must certify the lower and upper unnormalized energy targets via the displayed forty-step angular moment recurrence. No probabilistic fragment law enters this numerical task.
-- source:
--   Energy subgoal of Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/99ed0cf2-3720-5941-879a-3efa3471dec5 . Trial definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trial_logarithmic_moment_bounds :
    let D := fun (k : ℕ) (j : Fin 98264) =>
      let f := fun x : ℝ => if x ≤ k then (1:ℝ) else
        1 - Real.log (x/k) + if x ≤ 2*(k:ℝ) then 0 else
          ∫ u in 2*(k:ℝ)..x, Real.log ((u-k)/k) / u
      (trialMesh : ℝ) * (if j.val < k then 1 else ∫ x in (j.val:ℝ)..(j.val:ℝ)+1, f x)
    let K := fun t : ℕ => if t ≤ 89196 then 68225 else if t ≤ 95598 then 49152 else 46580
    let T := fun j : Fin 98264 => (trialCellMidpoint j.val : ℝ)
    let A := fun (w : ℕ → Fin 98264 → ℝ) (k : ℕ) (j : Fin 98264) =>
      w k j * (trialProfileValue j.val : ℝ) ^ 2
    let C := fun (r : ℕ) (s : Fin 11) =>
      (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
        (((r : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10)
    let M := fun (a : Fin 98264 → ℝ) =>
      Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin 98264 with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun e => T j ^ e)).prod * m (r - j.val) p.2)).sum) 40
    let G := fun w : ℕ → Fin 98264 → ℝ =>
      ∑ r ∈ Finset.range 98264, ∑ b, ∑ e, C r b * C r e *
        M (A w (K r)) r (trialAngularSignature b + trialAngularSignature e)
    ∃ L U : ℕ → Fin 98264 → ℝ,
      (∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ j,
         0 ≤ L k j ∧ L k j ≤ D k j ∧ D k j ≤ U k j) ∧
      (23685317816 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer ≤ G L ∧
      G U ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer := by sorry

end PrimeGap186
