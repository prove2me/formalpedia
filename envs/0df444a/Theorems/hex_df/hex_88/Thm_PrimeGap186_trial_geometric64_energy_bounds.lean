-- Prove2me | Theorems.hex_df.hex_88.Thm_PrimeGap186_trial_geometric64_energy_bounds
-- name    : PrimeGap186.trial_geometric64_energy_bounds
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:49:00.842579+00:00
-- url     : https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31
-- title:
--   Energy inequalities for fixed 64-term polynomial cell tables
-- statement:
--   Verify the two energy inequalities for fixed integer enclosures of the trial cell weights. Below each cutoff the weight is exact. Elsewhere integrate the indicated polynomial pieces, scale by 2⁶⁴, take the floor and allow seven units below and eight above before restoring the mesh scale. All logarithms in the cell construction have been eliminated. The forty-fold angular recurrence and the target constants are unchanged.
-- source:
--   Numerical certification subgoal for https://prove2.me/theorems/e53d9989-6644-59d7-8154-e147b1bd6b8e . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trial_geometric64_energy_bounds :
    let B := fun (k : ℕ) (j : Fin 98264) =>
      let R := fun t : ℝ => (∑ i ∈ Finset.range 64, (1-t/(2*(k:ℝ)))^i) / (2*(k:ℝ))
      let P := fun t : ℝ => ∫ u in (k:ℝ)..t, R u
      let Q := fun t : ℝ => ∫ u in 2*(k:ℝ)..t, P (u-k) * R u
      let a := ∫ x in (j.val:ℝ)..(j.val:ℝ)+1,
        1 - P x + if 2*k ≤ j.val then Q x else 0
      (⌊(2:ℝ)^64 * a⌋ : ℤ)
    let L := fun (k : ℕ) (j : Fin 98264) => (trialMesh:ℝ) *
      (if j.val < k then 1 else max 0 (((B k j:ℝ) - 7) / 2^64))
    let U := fun (k : ℕ) (j : Fin 98264) => (trialMesh:ℝ) *
      (if j.val < k then 1 else ((B k j:ℝ) + 8) / 2^64)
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
    (23685317816 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer ≤ G L ∧
      G U ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer := by sorry

end PrimeGap186
