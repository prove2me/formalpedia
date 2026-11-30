-- Prove2me | Theorems.hex_ce.hex_a0.Thm_SingularModuli_successCount_eq
-- name    : SingularModuli.successCount_eq
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-17T21:05:07.130987+00:00
-- url     : https://prove2.me/theorems/cea01e12-3e9c-44fd-aaa0-613befb95cb0
-- title:
--   The exact success count.
-- statement:
--   **The exact success count.** For a semiprime `N = pq` with distinct primes and
--   any integer polynomial `H`, the number of residues `j ∈ [0, N)` at which
--   `gcd (H(j), N)` is a nontrivial factor equals `r_p (q - r_q) + (p - r_p) r_q`,
--   where `r_m` is the number of roots of `H` modulo `m`.
--
--   ```lean
--   theorem SingularModuli.successCount_eq{p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
--       (H : Polynomial ℤ) :
--       haveI : NeZero p := ⟨hp.pos.ne'⟩
--       haveI : NeZero q := ⟨hq.pos.ne'⟩
--       successCount H (p * q)
--         = rootCount H p * (q - rootCount H q) + (p - rootCount H p) * rootCount H q := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/SingularModuli/RootCount.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/SingularModuli/RootCount.lean#L172

-- Thm stub generated from Cryptography/SingularModuli/RootCount.lean
import Mathlib
import Definitions.hex_78.hex_9b.Def_Cryptography_SingularModuli_GcdCriterion
import Definitions.hex_9a.hex_95.Def_Cryptography_SingularModuli_RootCount

/-!
# Singular Moduli Factoring, Step 2: exactly how many evaluation points work

Fix a monic `H ∈ ℤ[X]` (think: the Hilbert class polynomial `H_D`, which is
monic of degree the class number `h(D)`) and a semiprime `N = p q`.  By the
criterion of `GcdCriterion.lean`, an evaluation point `j₀` succeeds iff `j₀` is a
root of `H` mod exactly one of `p`, `q`.  Since that condition only depends on
`j₀ mod p` and `j₀ mod q`, the Chinese remainder theorem turns the count of
successful `j₀ ∈ [0, N)` into a product count.

Main results:

* `card_filter_xor_prod`   — the pure product-counting identity;
* `card_range_filter_crt`  — CRT transfer from `[0, pq)` to `ZMod p × ZMod q`;
* `successCount_eq`        — **the exact success count**
  `S = r_p (q - r_q) + (p - r_p) r_q`, where `r_m` is the number of roots of
  `H` mod `m`;
* `rootCount_le_natDegree` — `r_m ≤ deg H` (`= h` for a Hilbert class polynomial);
* `successCount_le`        — hence `S ≤ h (p + q)`: only an `O(h(p+q))`-sized
  subset of the `pq` residues is useful.

The last bound is the combinatorial source of the `√N` barrier proved in
`SqrtBarrier.lean`.
-/

open SingularModuli

open Polynomial Finset FactoringBarriers






/-! ## The product count -/


/-! ## Chinese remainder transfer -/


/-! ## The exact success count -/

theorem SingularModuli.successCount_eq{p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (H : Polynomial ℤ) :
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    haveI : NeZero q := ⟨hq.pos.ne'⟩
    successCount H (p * q)
      = rootCount H p * (q - rootCount H q) + (p - rootCount H p) * rootCount H q := by sorry
