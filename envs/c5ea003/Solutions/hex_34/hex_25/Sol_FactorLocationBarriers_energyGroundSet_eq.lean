-- Prove2me | solution 1 for FactorLocationBarriers.energyGroundSet_eq
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T08:56:54.357195+00:00
-- url     : https://prove2.me/submissions/c69a1ed7-0711-4bf4-80ed-59aae1dc0ed9

-- Sol generated from Tropical/FactorLocationBarriers.lean
import Mathlib
import Definitions.hex_1c.hex_74.Def_Tropical_FactorLocationBarriers
import Theorems.hex_09.hex_70.Thm_FactorLocationBarriers_divisors_semiprime

/-!
# Counting is free, locating is hard: the semiprime witness barriers

This file formalises the arithmetic core of the round-4 closures `HOLOG-MARGIN`,
`SPARSEREC`, `MPS-PARENT` and `OPO-FAC`. All four hypotheses proposed an exotic
resource (holographic partition functions, compressed sensing, tensor-network
ground states, optical Ising machines) for factoring a semiprime `N = p q`, and
all four were closed by the same structural fact, which we prove here:

* the *counting* data attached to `N` (number of divisor pairs = partition
  function `Z = τ(N) = 4`) is **constant across all semiprimes**, hence carries
  zero information (`card_divisors_semiprime`, `tau_cannot_locate`);
* the *witness* data is a 2-spike vector: exactly two divisors lie in the search
  window `[1, √N]`, namely `1` and `p` (`divisors_below_corner`), so the search
  space that must be aggregated has size `√N` with exactly one nontrivial hit
  (`nontrivial_witness_below_corner`);
* the ground space of the tensor-network / Ising energy `E(a,b) = (N - ab)²` is
  the four-point divisor set `{(1,N),(p,q),(q,p),(N,1)}` with no intermediate
  structure (`energyGroundSet_eq`, `energyGroundSet_ncard`), so descent has no
  gradient and random search succeeds with density `4/N²`.

The min-plus (tropical) thread: in logarithmic coordinates the divisor hyperbola
`x · y = N` is the tropical line `X ⊙ Y = N`, whose corner is at `√N`; every
divisor pair straddles that corner (`divisor_pair_straddles_corner`). The
"free witness aggregation" barrier is precisely the statement that locating the
unique nontrivial lattice point on one side of the corner costs the whole
window.
-/

open FactorLocationBarriers

/-! ## 1. The divisor set of a semiprime -/




/-! ## 2. The tropical corner: every divisor pair straddles `√N` -/


/-! ## 3. SPARSEREC: the witness vector is a 2-spike -/




/-! ## 4. MPS-PARENT / OPO-FAC: the ground space is a four-point delta -/


/-- Ground states are exactly the factorisations. -/
theorem energy_eq_zero_iff (N a b : ℕ) : energy N a b = 0 ↔ a * b = N := by
  rw [energy, pow_eq_zero_iff (two_ne_zero), sub_eq_zero]
  constructor
  · intro h; exact_mod_cast h.symm
  · intro h; exact_mod_cast h.symm






open FactorLocationBarriers in
theorem solution(p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    {ab : ℕ × ℕ | energy (p * q) ab.1 ab.2 = 0}
      = {(1, p * q), (p, q), (q, p), (p * q, 1)} := by
  have hp0 : p ≠ 0 := hp.pos.ne'
  have hq0 : q ≠ 0 := hq.pos.ne'
  ext ⟨a, b⟩
  simp only [Set.mem_setOf_eq, energy_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · intro hab
    have hdvd : a ∈ (p * q).divisors := by
      refine Nat.mem_divisors.mpr ⟨⟨b, hab.symm⟩, by positivity⟩
    rw [divisors_semiprime p q hp hq] at hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdvd
    rcases hdvd with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      rw [h, one_mul] at hab
      exact hab
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      rw [h] at hab
      exact Nat.eq_of_mul_eq_mul_left hp.pos hab
    · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
      rw [h] at hab
      exact Nat.eq_of_mul_eq_mul_left hq.pos (by rw [hab]; ring)
    · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
      rw [h] at hab
      exact Nat.eq_of_mul_eq_mul_left (show 0 < p * q by positivity) (by rw [hab]; ring)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring
