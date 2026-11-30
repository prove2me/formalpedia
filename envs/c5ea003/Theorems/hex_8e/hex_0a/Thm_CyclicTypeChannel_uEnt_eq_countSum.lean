-- Prove2me | Theorems.hex_8e.hex_0a.Thm_CyclicTypeChannel_uEnt_eq_countSum
-- name    : CyclicTypeChannel.uEnt_eq_countSum
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T19:21:56.263644+00:00
-- url     : https://prove2.me/theorems/8e0a8bdf-0a93-4ecb-96e5-4baa67caa557
-- title:
--   U ent eq count sum
-- statement:
--   Formal statement of `CyclicTypeChannel.uEnt_eq_countSum` from the Aether Catalog (Shared). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem CyclicTypeChannel.uEnt_eq_countSum(s : Finset α) (g : α → β) (cs : Multiset ℕ)
--       (h : (s.image g).val.map (fun v => (#{x ∈ s | g x = v} : ℕ)) = cs) :
--       uEnt s g = Real.logb 2 s.card
--         - (cs.map (fun c : ℕ => (c : ℝ) * Real.logb 2 (c : ℝ))).sum / s.card := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/CyclicTypeChannel.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/CyclicTypeChannel.lean#L188

-- Thm stub generated from Shared/CyclicTypeChannel.lean
import Mathlib
import Definitions.hex_e2.hex_c0.Def_Shared_CyclicTypeChannel
/-
# The cyclic splitting-type channel

A self-contained, formally verified account of the *splitting-type channel* of a
cyclic field extension.

For a prime `f` the Galois group of `ℚ(ζ_f)/ℚ` is `(ℤ/f)ˣ ≅ C n` with `n = f - 1`.
Writing an unramified prime `p` as `g ^ a` for a fixed generator `g`, the residue
degree (= the order of the Frobenius `p mod f`) is

  `T(p) = ord_f(p) = n / gcd(a, n)`.

This file develops:

* a general finite (counting) Shannon-entropy framework `uEnt`, its conditional
  version `condEnt` and the mutual information `mutInfo`;
* the general structural facts: the Shannon form of `uEnt`, non-negativity, the
  `log₂ |s|` cap, and the *data-processing* inequality for deterministic
  coarsenings;
* the group-theoretic grounding: `orderOf (g ^ a) = ordType n a` for a generator
  `g` of a cyclic group of order `n`, and the exact type-count law
  `#{a : ordType n a = d} = φ d`;
* exact closed-form evaluations of the type channel and of the *type-pair
  channel* of a semiprime for `n = 2, 4, 6, 10, 12, 16`, culminating in the
  headline fact that the pair channel of `C₄` and `C₆` carries strictly more
  than one bit.
-/

open CyclicTypeChannel

open Finset

/-! ## 1. A counting Shannon-entropy framework -/

variable {α β γ : Type*}





variable [DecidableEq β] {s : Finset α} {g : α → β}

theorem CyclicTypeChannel.uEnt_eq_countSum(s : Finset α) (g : α → β) (cs : Multiset ℕ)
    (h : (s.image g).val.map (fun v => (#{x ∈ s | g x = v} : ℕ)) = cs) :
    uEnt s g = Real.logb 2 s.card
      - (cs.map (fun c : ℕ => (c : ℝ) * Real.logb 2 (c : ℝ))).sum / s.card := by sorry
