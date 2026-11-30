-- Prove2me | Theorems.hex_36.hex_d6.Thm_RLHF_kl_nonneg
-- name    : RLHF.kl_nonneg
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T22:41:29.653294+00:00
-- url     : https://prove2.me/theorems/36d6bf21-6c96-4ad7-b98b-eb26a8a7e1f0
-- title:
--   Gibbs' inequality.
-- statement:
--   **Gibbs' inequality.**  The KL divergence of a distribution from a positive distribution
--   is nonnegative.
--
--   ```lean
--   theorem RLHF.kl_nonneg{q p : Ω → ℝ} (hq : IsDist q) (hp : IsPosDist p) : 0 ≤ klDiv q p := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `NumberTheory/RLHFGibbsVariational.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/NumberTheory/RLHFGibbsVariational.lean#L69

-- Thm stub generated from NumberTheory/RLHFGibbsVariational.lean
import Mathlib
import Definitions.hex_61.hex_29.Def_NumberTheory_RLHFGibbsVariational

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

theorem RLHF.kl_nonneg{q p : Ω → ℝ} (hq : IsDist q) (hp : IsPosDist p) : 0 ≤ klDiv q p := by sorry
