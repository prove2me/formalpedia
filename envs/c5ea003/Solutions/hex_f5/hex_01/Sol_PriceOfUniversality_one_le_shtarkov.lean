-- Prove2me | solution 1 for PriceOfUniversality.one_le_shtarkov
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T03:51:59.862713+00:00
-- url     : https://prove2.me/submissions/00a68371-c347-48d1-975b-f671dea689e5

-- Sol generated from Novelty/UniversalRedundancyShtarkov.lean
import Mathlib
import Definitions.hex_b1.hex_36.Def_Novelty_UniversalRedundancyCore
import Definitions.hex_c8.hex_e6.Def_Novelty_UniversalRedundancyMinimax
import Definitions.hex_d7.hex_32.Def_Novelty_UniversalRedundancyShtarkov
import Theorems.hex_81.hex_ac.Thm_PriceOfUniversality_le_maxLik
/-
# The price of universality, III: the exact minimax regret (Shtarkov sum)

The average-case analysis of `UniversalRedundancyMinimax` prices universality by
the mutual information of a prior.  Here we compute the **worst-case** (pointwise)
price *exactly*, with no `± 1` slack and no prior: for a finite class of sources
`{p θ}` on a finite alphabet the minimax pointwise regret is

  `log₂ S`,   where   `S = ∑ a, max_θ (p θ a)`

is the **Shtarkov sum** of the class, and the optimum is attained by the
normalised maximum likelihood (NML) distribution `nml p a = (max_θ p θ a) / S`.

Main results:

* `nml_regret_le` / `nml_isPMF` — achievability: NML never loses more than
  `log₂ S` bits against the best member of the class, on any message.
* `exists_regret_ge_logb_shtarkov` — converse: every coding distribution loses at
  least `log₂ S` bits on some message against some member of the class.
* `minimax_regret_eq_logb_shtarkov` — the two halves combined: the exact minimax
  regret.
* `code_regret_ge_logb_shtarkov` — the same converse stated for genuine integer
  code lengths satisfying Kraft's inequality.
* `shtarkov_disjointSupports` — `S = m` for `m` perfectly distinguishable
  sources, so the exact price of universality there is `log₂ m` bits.
* `one_le_shtarkov` — universality never helps: `S ≥ 1`, i.e. the regret is
  always nonnegative.
-/

open PriceOfUniversality

open Finset Real

variable {A : Type*} [Fintype A] [Nonempty A] {Θ : Type*} [Fintype Θ] [Nonempty Θ]

/-! ## The Shtarkov sum and the NML distribution -/










/-! ## Achievability: NML pays at most `log₂ S` -/



/-! ## Converse: no coding distribution can pay less than `log₂ S` -/





/-! ## The exact price for perfectly distinguishable sources -/




open PriceOfUniversality in
omit [Nonempty A] in
theorem solution{p : Θ → A → ℝ} (hp : ∀ θ, IsPMF (p θ)) : 1 ≤ shtarkov p := by
  obtain ⟨θ⟩ := ‹Nonempty Θ›
  calc (1:ℝ) = ∑ a, p θ a := (hp θ).total.symm
    _ ≤ ∑ a, maxLik p a := Finset.sum_le_sum fun a _ => le_maxLik p θ a
