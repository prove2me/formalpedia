-- Prove2me | solution 1 for GCDMoment.gcdMoment_gt_local_of_not_prime
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T00:17:03.222697+00:00
-- url     : https://prove2.me/submissions/75b5117b-2f36-4829-9427-5f4932bc4ce0

-- Sol generated from Novelty/GCDMomentMultiplicative.lean
import Mathlib
import Definitions.hex_24.hex_7b.Def_Novelty_GCDMomentMultiplicative
import Definitions.hex_76.hex_ca.Def_Novelty_GCDMomentPairInversion
import Definitions.hex_9d.hex_ca.Def_Novelty_GCDMomentTraceWitness
import Theorems.hex_d2.hex_87.Thm_GCDMoment_gcdMoment_eq_sum_divisors

/-!
# The gcd moments are a multiplicative family: beyond semiprimes

`Novelty.GCDMomentTraceWitness` computes `M_k(N) = ∑_{x < N} gcd(N,x)^k` for a *semiprime*
`N = pq` and reads off the trace-witness structure.  This file removes the semiprime
restriction: `M_k` is the Dirichlet convolution `(n ↦ n^k) * φ`, hence multiplicative, so its
value at an arbitrary modulus is a product over the prime-power part of the factorisation.

The consequence for the trace-witness picture is sharp.  For a *squarefree* modulus

`M_k(n) = ∏_{p ∣ n} (p^k + p − 1)`,

so the moment is an Euler product over the prime factors: it is not just a symmetric function
of the factors, it is a **completely split** one, with one local factor per prime.  Specialising
to `n = pq` reproduces the semiprime four-term formula, and shows that the four terms of the
closed form are nothing but the expansion of a two-factor Euler product.

## Main results

* `gcdMomentAF` — the gcd moment as an arithmetic function, `pow k * phiAF`.
* `gcdMomentAF_isMultiplicative` — multiplicativity.
* `gcdMomentAF_apply_eq` — the arithmetic function agrees with `gcdMoment` on `n > 0`.
* `gcdMoment_mul_of_coprime` — `M_k(mn) = M_k(m) M_k(n)` for coprime `m, n > 0`.
* `gcdMoment_prime` — the local factor `M_k(p) = p^k + p − 1`.
* `gcdMoment_prime_pow`, `gcdMoment_prime_pow_closed` — the local factor at a prime power,
  `∑_{i ≤ e} p^{ik} φ(p^{e−i}) = p^{ek} + (p−1)∑_{i<e} p^{ik} p^{e−1−i}`.
* `gcdMoment_squarefree` — **the Euler product** `M_k(n) = ∏_{p ∣ n} (p^k + p − 1)`.
* `gcdMoment_ge_local`, `gcdMoment_gt_local_of_not_prime`, `gcdMoment_eq_local_iff_prime` —
  **the moment detects primality**: `M_k(n) ≥ n^k + n − 1` always, with equality iff `n` is
  prime.
* `gcdMoment_semiprime_euler` — the semiprime case as a two-factor product, and
  `gcdMoment_semiprime_euler_eq_four_terms` — its agreement with the closed form of the
  companion file.
* `gcdMoment_factorization` — the general modulus: a product over the prime factorisation.
* `pairMoment_eq_euler` — the predicted moment of a *candidate* factorisation is the same
  two-factor Euler product, which is what makes the inversion analysis of the companion files
  a statement about local factors.
* `euler_local_factor_refine`, `pairMoment_gt_trivial` — the local factor `t ↦ t^k + t − 1` is
  strictly submultiplicative on `t ≥ 2`: refining a factorisation strictly raises the moment.
* `eulerProd_ge_eulerLocal`, `eulerProd_gt_eulerLocal` — the same for an arbitrary number of
  factors: any splitting into `r ≥ 2` parts strictly raises the predicted moment.
-/

open GCDMoment

open Finset ArithmeticFunction













/-! ### The moment detects primality exactly

Gauss's identity `∑_{d ∣ n} φ(d) = n` gives a universal lower bound `M_k(n) ≥ n^k + n − 1`,
attained precisely at the primes.  So the local Euler factor is not merely the value of the
moment at a prime: it is the *minimum* of the moment over all moduli of a given size, and the
excess `M_k(n) − (n^k + n − 1)` is a strictly positive measure of how composite `n` is. -/






/-! ### The predicted moment is itself an Euler product

The inversion analysis of `Novelty.GCDMomentPairInversion` is built on `pairMoment`, the moment
a candidate factorisation `N = ab` predicts.  The multiplicative picture explains its shape: it
is exactly the two-factor Euler product with the *candidate* factors in place of the primes.
Monotonicity in the spread — the engine of the identifiability theorems — is therefore the
statement that the local factor `t ↦ t^k + t − 1` is log-convex enough to make the product
increase as the factors move apart. -/





/-! ### The `r`-factor refinement law -/









/-- Sanity checks of the Euler product against brute-force enumeration:
`M_2(6) = (2²+2−1)(3²+3−1) = 5·11` and `M_3(30) = 9·29·129`. -/
example : gcdMoment 2 6 = (2 ^ 2 + 2 - 1) * (3 ^ 2 + 3 - 1) := by decide
example : gcdMoment 3 30 = (2 ^ 3 + 2 - 1) * (3 ^ 3 + 3 - 1) * (5 ^ 3 + 5 - 1) := by decide
example : gcdMoment 2 12 = gcdMoment 2 4 * gcdMoment 2 3 := by decide


open GCDMoment in
theorem solution{n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) {k : ℕ}
    (hk : 1 ≤ k) : n ^ k + n - 1 < gcdMoment k n := by
  classical
  have hn0 : 0 < n := by omega
  rw [gcdMoment_eq_sum_divisors k n hn0]
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n hn0.ne'
  have hg : ∑ d ∈ n.divisors, Nat.totient (n / d) = n := by
    rw [Nat.sum_div_divisors]; exact Nat.sum_totient n
  have hgsplit := Finset.add_sum_erase n.divisors (fun d => Nat.totient (n / d)) hmem
  rw [hg] at hgsplit
  simp only [Nat.div_self hn0, Nat.totient_one] at hgsplit
  obtain ⟨m, hmdvd, hm1, hmn⟩ : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n := by
    by_contra hc
    push_neg at hc
    exact hnp (Nat.prime_def.2 ⟨hn, fun m hm => by
      rcases eq_or_ne m 1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (hc m hm h1)⟩)
  have hmem' : m ∈ n.divisors.erase n :=
    Finset.mem_erase.2 ⟨hmn, Nat.mem_divisors.2 ⟨hmdvd, hn0.ne'⟩⟩
  have hlt : ∑ d ∈ n.divisors.erase n, Nat.totient (n / d)
      < ∑ d ∈ n.divisors.erase n, d ^ k * Nat.totient (n / d) := by
    refine Finset.sum_lt_sum (fun d hd => ?_) ⟨m, hmem', ?_⟩
    · have hd0 : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · have hm0 : 0 < m := Nat.pos_of_mem_divisors (Nat.mem_divisors.2 ⟨hmdvd, hn0.ne'⟩)
      have hm2 : 2 ≤ m := by omega
      have hmk : 2 ≤ m ^ k := le_trans hm2 (Nat.le_self_pow (by omega) m)
      have htot : 0 < Nat.totient (n / m) :=
        Nat.totient_pos.2 (Nat.div_pos (Nat.le_of_dvd hn0 hmdvd) hm0)
      calc Nat.totient (n / m) < 2 * Nat.totient (n / m) := by omega
        _ ≤ m ^ k * Nat.totient (n / m) := Nat.mul_le_mul_right _ hmk
  have hsplit := Finset.add_sum_erase n.divisors (fun d => d ^ k * Nat.totient (n / d)) hmem
  simp only [Nat.div_self hn0, Nat.totient_one, mul_one] at hsplit
  omega
