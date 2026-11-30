-- Prove2me | Theorems.hex_65.hex_a8.Thm_ThermoProof_erasedBits_eq_zero_iff_injective
-- name    : ThermoProof.erasedBits_eq_zero_iff_injective
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T16:39:28.974396+00:00
-- url     : https://prove2.me/theorems/65a82f40-9ca6-4571-98e4-cec4a05164bd
-- title:
--   Reversibility criterion.
-- statement:
--   **Reversibility criterion.** A step erases exactly zero bits iff it is injective, i.e.
--   logically reversible.
--
--   ```lean
--   theorem ThermoProof.erasedBits_eq_zero_iff_injective{α β : Type*} [Fintype α] [DecidableEq β] [Nonempty α]
--       (f : α → β) : erasedBits f = 0 ↔ Function.Injective f := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ThermodynamicsOfProof.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ThermodynamicsOfProof.lean#L82

-- Thm stub generated from Novelty/ThermodynamicsOfProof.lean
import Mathlib
import Definitions.hex_c0.hex_06.Def_Novelty_ThermodynamicsOfProof

/-!
# Thermodynamics of Mathematical Proof

A **Landauer-like principle for mathematical reasoning**.

We model a single *proof step* (a rewrite, a case merge, a lookup, a verification) as a
function `f : α → β` between finite state spaces.  Physically, a computation that is
*logically irreversible* — one that maps several distinct inputs to the same output —
must dump the lost distinctions into the environment.  Landauer's principle states that
erasing one bit of information costs at least `k_B · T · ln 2` of dissipated entropy.

The information erased by the step `f` is the drop in Shannon capacity of the register:

  `erasedBits f = log₂ (card α) − log₂ (image size of f)`.

## Main results

* `erasedBits_nonneg` — a proof step never *un*-erases information.
* `erasedBits_eq_zero_iff_injective` — **reversibility criterion**: a step erases zero bits
  iff it is injective (logically reversible).
* `landauerCost_pos_of_not_injective` — **Landauer's principle**: an irreversible step costs
  strictly positive entropy at positive temperature.
* `erasedBits_lower_bound` — the erasure of any step into a `card β`-state register is at
  least `log₂(card α) − log₂(card β)`.
* `erasedBits_mono_comp` — **erasure is monotone along a proof pipeline**: composing steps
  can only accumulate erasure, never undo it (a data-processing inequality).
* `erasedBits_bennett` — **Bennett's reversible embedding**: *retaining the input* makes any
  step reversible (erases zero bits), so erasure is not forced by computation per se.
* `erasedBits_collapse` / `erasedBits_bigCollapse` — explicit families realising *linear*
  and *exponential* erasure in a size parameter.
* `exponential_erasure_separation` — there are theorems (state collapses) whose verification
  erases unboundedly (indeed exponentially) many bits.
* `incompressible` — a Kolmogorov counting bound: the `2ⁿ` Boolean predicates on `n` bits
  cannot be injectively coded by the `2ⁿ − 1` programs of length `< n`, so some predicate has
  no proof/description shorter than `n` bits — its verification erases `≥ n · k_B T ln 2`.
-/

open Finset Real

open ThermoProof

/-! ## Information erased by a proof step -/

theorem ThermoProof.erasedBits_eq_zero_iff_injective{α β : Type*} [Fintype α] [DecidableEq β] [Nonempty α]
    (f : α → β) : erasedBits f = 0 ↔ Function.Injective f := by sorry
