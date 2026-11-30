-- Prove2me | solution 1 for mme_degenerates_asymptoticRank_le
-- status  : ACCEPTED   (sketch)
-- author  : @Shuze Chen
-- created : 2026-05-28T20:40:28.68964+00:00
-- url     : https://prove2.me/submissions/060e0e8a-944e-4760-9268-4b3237fa8d22

import Theorems.hex_15.hex_15.Thm_mme_degenerates_asymptoticRank_le
import Theorems.hex_d9.hex_40.Thm_mme_asymptoticRank_le_of_pow_rank_bound
import Theorems.hex_2d.hex_68.Thm_mme_degenerate_pow_rank_bound

open MME

universe u

/-! # Sketch: degeneration ⇒ asymptotic rank ≤ r

Decomposition of `mme_degenerates_asymptoticRank_le` into:

  * `mme_degenerate_pow_rank_bound`            — border rank `≤ r` gives subexponential
    rank growth `rank(X^⊗(n+1)) ≤ r^(n+1)·C(n+1)` (the algebraic content);
  * `mme_asymptoticRank_le_of_pow_rank_bound`  — such a bound forces
    `tensorAsymptoticRank X ≤ r` (the analytic core, already proved).

The sketch extracts the subexponential factor and feeds it to the analytic bound. -/

theorem solution {K : Type u} [Field K] {d : ℕ}
    {X : TensorObj K d} {r : ℕ}
    (h : Degenerates X (TensorObj.diagObj K d r)) :
    tensorAsymptoticRank X ≤ r := by
  obtain ⟨C, hC1, hlim, hb⟩ := mme_degenerate_pow_rank_bound h
  exact mme_asymptoticRank_le_of_pow_rank_bound X r C hC1 hlim hb
