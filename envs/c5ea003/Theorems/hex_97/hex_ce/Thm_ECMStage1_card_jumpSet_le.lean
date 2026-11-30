-- Prove2me | Theorems.hex_97.hex_ce.Thm_ECMStage1_card_jumpSet_le
-- name    : ECMStage1.card_jumpSet_le
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:32:04.153975+00:00
-- url     : https://prove2.me/theorems/97ce91eb-9085-43d1-841c-ce04806283b3
-- title:
--   Card jumpSet le
-- statement:
--   Formal statement of `ECMStage1.card_jumpSet_le` from the Aether Catalog (Shared). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem ECMStage1.card_jumpSet_le{m B : ℕ} (hm : m ≠ 0) (hB : B ≠ 0) :
--       (jumpSet m B).card ≤ m.primeFactors.card ∧ m.primeFactors.card ≤ Nat.log 2 m := by sorry
--
--
--   /-! ## Early fire, quantitatively -/
--
--
--
--
--
--
--   /-! ## Several curves -/
--
--
--
--   /-! ## The collision heuristic is the wrong model -/
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/ECMStage1FiringRate.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/ECMStage1FiringRate.lean#L191

-- Thm stub generated from Shared/ECMStage1FiringRate.lean
import Mathlib
import Definitions.hex_ab.hex_77.Def_Shared_ECMStage1FiringRate
import Definitions.hex_0d.hex_1d.Def_Shared_ECMStage1OrderCompletion

/-!
# Exact stage-1 firing rates, the gcd staircase, and why the collision model is the wrong one

`Catalog.Shared.ECMStage1OrderCompletion` proved that stage-1 firing is a divisibility,
and that its position in the prime schedule is the largest prime factor of the point's
order.  This file turns those two facts into exact *counts*, which is the level at
which experiments 570 / 595 measured the phenomenon.

Working in the cyclic group of order `m` (the model of the group of points used
throughout the ECM literature: a random point is a uniformly random residue mod `m`),
we prove:

* **Exact rate** (`card_firingSet`).  The number of points killed by a scalar `k` is
  *exactly* `gcd(m, k)` — never a Poisson-type expression.  In particular the success
  rate at bound `B` is `gcd(m, k(B)) / m`.
* **Scale invariance of the firing count** (`card_firingSet_scale_invariant`).
  Multiplying the order by any factor coprime to the scalar changes neither the set
  of prime powers that matter nor the firing count: the mechanism does not degrade as
  the modulus grows, only the denominator does.
* **The gcd staircase** (`gcd_stage1_flat`, `jumpSet_subset_primeFactors`,
  `card_jumpSet_le`).  The cumulative firing count `C ↦ gcd(m, k(B,C))` is *flat*
  between prime divisors of `m` and jumps only at primes dividing `m`; there are at
  most `ω(m) ≤ log₂ m` jumps among the `π(B)` steps of the schedule.  So the
  firing-position distribution is a step function supported on `≤ log₂ m` positions:
  it cannot be the uniform distribution on the schedule once `π(B) > log₂ m`
  (`firing_positions_not_uniform`).  This is the unconditional skeleton under the
  observed KS rejections.
* **Early fire** (`gcd_stage1_full_dvd_prefix_mul_largePart`, `firing_by_cutoff_ge`).
  All but a factor `s = ∏ {q^{v_q(m)} : q ∣ m, q > L}` of the firing points already
  fire by cutoff `L`.  Orders whose large-prime part is small therefore fire in the
  first few percent of the schedule — quantitatively, not just qualitatively.
* **Multi-curve amplification** (`card_multiCurve_success`, `multiCurve_rate`).
  With `c` independent points the success count is exactly `m^c - (m - gcd(m,k))^c`,
  i.e. the rate is exactly `1 - (1 - ρ)^c` with `ρ = gcd(m,k)/m`.
* **The collision model is subdominant** (`orderCompletion_beats_collision_heuristic`).
  A single explicit order shows the order-completion rate exceeding the heuristic
  collision rate `≈ 1.44·B/m` by a factor `> 25`; the two models are not perturbations
  of one another.
-/

open ECMStage1

open Finset

/-! ## The exact firing count in a cyclic group of order `m` -/





/-! ## The gcd staircase: flatness between prime divisors -/

theorem ECMStage1.card_jumpSet_le{m B : ℕ} (hm : m ≠ 0) (hB : B ≠ 0) :
    (jumpSet m B).card ≤ m.primeFactors.card ∧ m.primeFactors.card ≤ Nat.log 2 m := by sorry
