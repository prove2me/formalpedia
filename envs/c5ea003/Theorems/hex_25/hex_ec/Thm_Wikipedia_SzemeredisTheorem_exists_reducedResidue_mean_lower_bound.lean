-- Prove2me | Theorems.hex_25.hex_ec.Thm_Wikipedia_SzemeredisTheorem_exists_reducedResidue_mean_lower_bound
-- name    : Wikipedia.SzemeredisTheorem.exists_reducedResidue_mean_lower_bound
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-14T10:02:49.260641+00:00
-- url     : https://prove2.me/theorems/25ecad4a-e8c6-452b-ab26-1565e951e1c5
-- title:
--   An exact prime-count lower bound for a reduced-residue mean
-- statement:
--   Let $N\ne0$, $\alpha\ge0$, $W=\operatorname{primorial}(w)$, and $X=\operatorname{wTrickPrimeScale}(W,N)$, with $w\le\lfloor X/4\rfloor$. Some reduced residue $b$ modulo $W$ has W-tricked prime-weight mean at least $(\alpha/W)|\operatorname{primesInQuarterInterval}(X)|\log(\lfloor X/4\rfloor+1)/N$.
-- source:
--   https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/GreenTao/Primes/WTrickDensity.lean#L278-L339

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

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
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

theorem Wikipedia.SzemeredisTheorem.exists_reducedResidue_mean_lower_bound
    {w N : ℕ} [NeZero N] {α : ℝ} (hα : 0 ≤ α)
    (hw : w ≤ wTrickPrimeScale (primorial w) N / 4) :
    ∃ b ∈ reducedResidues (primorial w),
      (((α / (primorial w : ℝ)) *
          (#(primesInQuarterInterval
            (wTrickPrimeScale (primorial w) N)) : ℝ) *
          log (wTrickPrimeScale (primorial w) N / 4 + 1 : ℕ)) / N) ≤
        mean
          (wTrickedPrimeWeight α (primorial w) b :
            ZMod N → ℝ) := by sorry
