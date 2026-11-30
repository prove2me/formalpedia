-- Prove2me | solution 1 for RLHF.variational_strict
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T03:34:10.676461+00:00
-- url     : https://prove2.me/submissions/c1aecc3e-487f-4b60-ac6a-c2fa6732df35

-- Sol generated from NumberTheory/RLHFGibbsVariational.lean
import Mathlib
import Definitions.hex_61.hex_29.Def_NumberTheory_RLHFGibbsVariational
import Theorems.hex_e6.hex_d5.Thm_RLHF_gibbsPolicy_isPosDist
import Theorems.hex_26.hex_84.Thm_RLHF_kl_eq_zero_iff
import Theorems.hex_36.hex_d6.Thm_RLHF_kl_nonneg
import Theorems.hex_cc.hex_48.Thm_RLHF_objective_eq_sub_kl_gibbs

/-!
# The Gibbs variational principle for KL-regularized RLHF

This module is the root of the RLHF thread of the catalog.  It sets up the finite
KL-regularized alignment problem and proves the Gibbs variational principle that all the
downstream files use.

For a finite response space `Ω`, a reward model `r : Ω → ℝ`, a strictly positive reference
(SFT) policy `p : Ω → ℝ` and a KL coefficient `β > 0`, the RLHF objective at a policy `q` is

```
objective β r p q = 𝔼_q[r] − β · KL(q ‖ p).
```

Main results.

* `RLHF.kl_nonneg` — Gibbs' inequality: `KL(q ‖ p) ≥ 0` for a distribution `q` and a
  positive distribution `p`.
* `RLHF.kl_eq_zero_iff` — the equality case: `KL(q ‖ p) = 0 ↔ q = p`.
* `RLHF.objective_eq_sub_kl_gibbs` — the *pivot identity*
  `objective β r p q = β log Z(β) − β · KL(q ‖ π_β)`, where `π_β` is the Gibbs (tilted)
  policy and `Z(β) = ∑_y p y · exp(r y / β)` the partition function.
* `RLHF.variational_principle` and `RLHF.variational_strict` — consequently `β log Z` is the
  optimal value of the RLHF objective, attained *only* at the Gibbs policy
  (`RLHF.objective_gibbs`).
* `RLHF.reference_le_free_energy` — RLHF never hurts: the optimal value dominates the value
  of the reference policy.
-/

open RLHF

open Finset

variable {Ω : Type*} [Fintype Ω]

/-! ## 1. Policies -/




/-! ## 2. Kullback–Leibler divergence -/





/-! ## 3. Partition function, Gibbs policy and the RLHF objective -/




variable [Nonempty Ω]










open RLHF in
theorem solution{β : ℝ} {r p q : Ω → ℝ} (hβ : 0 < β) (hp : IsPosDist p)
    (hq : IsDist q) (hne : q ≠ gibbsPolicy β r p) :
    objective β r p q < β * Real.log (partition β r p) := by
  have hgd := (gibbsPolicy_isPosDist (β := β) (r := r) hp)
  have hkl : 0 ≤ klDiv q (gibbsPolicy β r p) := kl_nonneg hq hgd
  have hne0 : klDiv q (gibbsPolicy β r p) ≠ 0 := fun h => hne ((kl_eq_zero_iff hq hgd).1 h)
  have hpos : 0 < klDiv q (gibbsPolicy β r p) := lt_of_le_of_ne hkl (Ne.symm hne0)
  rw [objective_eq_sub_kl_gibbs hβ hp hq]
  nlinarith
