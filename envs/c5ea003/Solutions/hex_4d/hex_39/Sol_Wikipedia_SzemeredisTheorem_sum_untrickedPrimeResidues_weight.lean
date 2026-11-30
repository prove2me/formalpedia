-- Prove2me | solution 1 for Wikipedia.SzemeredisTheorem.sum_untrickedPrimeResidues_weight
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-14T11:47:18.005447+00:00
-- url     : https://prove2.me/submissions/91e0ff7e-3134-46bd-a96b-8a053601ed28

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_08.hex_2d.Def_GreenTaoPort_Wikipedia_GreenTao_Parameters
import Definitions.hex_a5.hex_c7.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_Chebyshev
import Definitions.hex_0c.hex_66.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_ReducedResidues
import Definitions.hex_d9.hex_85.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrick
import Definitions.hex_0f.hex_9d.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrickDensity
import Definitions.hex_e8.hex_21.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_TruncatedDivisorSum
import Definitions.hex_70.hex_1a.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Finite_Mean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
import Theorems.hex_02.hex_01.Thm_Wikipedia_SzemeredisTheorem_untrickPrime_mem_greenTaoInterval
import Theorems.hex_10.hex_09.Thm_Wikipedia_SzemeredisTheorem_wTrickedPrimeWeight_untrickPrimeZMod

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

section



namespace Wikipedia.SzemeredisTheorem

open Finset Real
open Filter Asymptotics



@[simp]
theorem mem_primesInQuarterInterval {X p : ℕ} :
    p ∈ primesInQuarterInterval X ↔
      p.Prime ∧ X / 4 < p ∧ p ≤ X := by
  simp [primesInQuarterInterval, and_left_comm, and_comm]





























end Wikipedia.SzemeredisTheorem

end

section





namespace Wikipedia.SzemeredisTheorem

open Finset











@[simp]
theorem mem_residueFiber {S : Finset ℕ} {W b n : ℕ} :
    n ∈ residueFiber S W b ↔ n ∈ S ∧ n % W = b := by
  simp [residueFiber]















end Wikipedia.SzemeredisTheorem

end

section




/-!
# W-tricked prime weight and Selberg majorant

This file defines the two functions compared in the final transference
argument.  Both are localized to a short interval of standard
representatives.  Outside that interval the prime weight is zero and the
majorant is one; inside it, the majorant is the normalized Selberg square at
`W * n + b`.
-/

namespace Wikipedia.SzemeredisTheorem



@[simp]
theorem mem_greenTaoInterval {N n : ℕ} :
    n ∈ greenTaoInterval N ↔ N / 64 ≤ n ∧ n ≤ N / 4 := by
  simp [greenTaoInterval]























end Wikipedia.SzemeredisTheorem

end

section






/-!
# From primes in a quarter interval to a dense W-tricked prime weight

This file supplies the finite arithmetic bridge in the `W`-trick.  We take
`X = W * (N / 8)`, choose one reduced class among the primes in `(X / 4, X]`,
and send a prime `p` in that class to `(p - b) / W`.  The generous constants
in `greenTaoInterval` make this quotient lie in `[N / 64, N / 4]`.
-/

namespace Wikipedia.SzemeredisTheorem

open Finset Real Filter
open scoped BigOperators





@[simp]
theorem mem_quarterIntervalResidueClass {W N b p : ℕ} :
    p ∈ quarterIntervalResidueClass W N b ↔
      p.Prime ∧
        wTrickPrimeScale W N / 4 < p ∧
        p ≤ wTrickPrimeScale W N ∧
        p % W = b := by
  simp only [quarterIntervalResidueClass, mem_residueFiber,
    mem_primesInQuarterInterval]
  tauto





/-- On an actual residue class, subtracting the residue before division gives
the ordinary quotient. -/
theorem untrickPrime_eq_div {W b p : ℕ} (hW : 0 < W)
    (hmod : p % W = b) :
    untrickPrime W b p = p / W := by
  have hb : b ≤ p := by
    rw [← hmod]
    exact Nat.mod_le p W
  have hdecomp : W * (p / W) + b = p := by
    simpa [hmod] using Nat.div_add_mod p W
  have hsub : p - b = W * (p / W) := by
    omega
  rw [untrickPrime, hsub, Nat.mul_div_cancel_left _ hW]

/-- Reapplying the affine `W`-trick recovers the original natural number. -/
theorem w_mul_untrickPrime_add {W b p : ℕ} (hW : 0 < W)
    (hmod : p % W = b) :
    W * untrickPrime W b p + b = p := by
  rw [untrickPrime_eq_div hW hmod]
  simpa [hmod] using Nat.div_add_mod p W





/-- The untricked parameter is a standard representative modulo `N`. -/
theorem untrickPrime_lt {W N b p : ℕ} [NeZero N]
    (hW : 0 < W) (hp : p ∈ quarterIntervalResidueClass W N b) :
    untrickPrime W b p < N := by
  have hmem := mem_greenTaoInterval.mp
    (untrickPrime_mem_greenTaoInterval hW hp)
  exact hmem.2.trans_lt
    (Nat.div_lt_self (NeZero.pos N) (by norm_num))

/-- Casting an untricked parameter into `ZMod N` does not change its
standard representative. -/
@[simp]
theorem val_untrickPrimeZMod {W N b p : ℕ} [NeZero N]
    (hW : 0 < W) (hp : p ∈ quarterIntervalResidueClass W N b) :
    (untrickPrimeZMod N W b p).val = untrickPrime W b p := by
  exact ZMod.val_natCast_of_lt (untrickPrime_lt hW hp)

/-- The cyclic-group affine value of the untricked parameter is the original
prime. -/
@[simp]
theorem wTrickedValue_untrickPrimeZMod {W N b p : ℕ} [NeZero N]
    (hW : 0 < W) (hp : p ∈ quarterIntervalResidueClass W N b) :
    wTrickedValue W b (untrickPrimeZMod N W b p) = p := by
  rw [wTrickedValue, val_untrickPrimeZMod hW hp]
  exact w_mul_untrickPrime_add hW
    (mem_quarterIntervalResidueClass.mp hp).2.2.2

/-- Distinct primes in the chosen residue class give distinct elements of
`ZMod N`. -/
theorem untrickPrimeZMod_injOn {W N b : ℕ} [NeZero N]
    (hW : 0 < W) :
    Set.InjOn (untrickPrimeZMod N W b)
      (quarterIntervalResidueClass W N b) := by
  intro p hp q hq hpq
  calc
    p = wTrickedValue W b (untrickPrimeZMod N W b p) :=
      (wTrickedValue_untrickPrimeZMod hW hp).symm
    _ = wTrickedValue W b (untrickPrimeZMod N W b q) := by rw [hpq]
    _ = q := wTrickedValue_untrickPrimeZMod hW hq















































end Wikipedia.SzemeredisTheorem

end
/-!
# From primes in a quarter interval to a dense W-tricked prime weight

This file supplies the finite arithmetic bridge in the `W`-trick.  We take
`X = W * (N / 8)`, choose one reduced class among the primes in `(X / 4, X]`,
and send a prime `p` in that class to `(p - b) / W`.  The generous constants
in `greenTaoInterval` make this quotient lie in `[N / 64, N / 4]`.
-/
open Wikipedia.SzemeredisTheorem
open Finset Real Filter
open scoped BigOperators

open Wikipedia.SzemeredisTheorem in
/-- Exact logarithmic mass carried by the embedded prime class. -/
theorem solution
    {W N b : ℕ} [NeZero N] (α : ℝ) (hW : 0 < W) :
    ∑ n ∈ untrickedPrimeResidues N W b,
        wTrickedPrimeWeight α W b n =
      α * ((W.totient : ℝ) / W) *
        ∑ p ∈ quarterIntervalResidueClass W N b, log p := by
  rw [untrickedPrimeResidues,
    Finset.sum_image (untrickPrimeZMod_injOn hW)]
  calc
    ∑ p ∈ quarterIntervalResidueClass W N b,
          wTrickedPrimeWeight α W b (untrickPrimeZMod N W b p) =
        ∑ p ∈ quarterIntervalResidueClass W N b,
          α * ((W.totient : ℝ) / W) * log p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact wTrickedPrimeWeight_untrickPrimeZMod α hW hp
    _ = α * ((W.totient : ℝ) / W) *
          ∑ p ∈ quarterIntervalResidueClass W N b, log p := by
      rw [Finset.mul_sum]
