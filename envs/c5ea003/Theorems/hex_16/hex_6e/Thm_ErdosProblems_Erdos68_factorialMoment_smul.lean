-- Prove2me | Theorems.hex_16.hex_6e.Thm_ErdosProblems_Erdos68_factorialMoment_smul
-- name    : ErdosProblems.Erdos68.factorialMoment_smul
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T16:03:35.275188+00:00
-- url     : https://prove2.me/theorems/166e258a-b095-4fd8-9826-aab6a97605d2
-- title:
--   Factorial Moment scalar multiplication
-- statement:
--   Multiplying every coefficient by integer z multiplies the factorial moment by z.
-- source:
--   Pinned Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/fcb1eff5111efabc25fcf3dfcd6ec48d42ef345c/ErdosProblems/Erdos68/DivisorChannelBasis.lean#L73-L81
--   Correspondence: finite channel-moment analysis for Erdős #68. No novelty or whole-problem claim.

import Definitions.hex_2e.hex_6d.Def_ErdosProblems_Erdos68_FactorialChannelCertificate
import Definitions.hex_35.hex_73.Def_ErdosProblems_Erdos68_DivisorChannelBasis
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring

/-!
# Divisor-coordinate channel basis for Erdős problem 68

The adjacent difference `T_n = n e_{n-1} - e_n` hits exactly the divisor
channels of index `n`.  Subtracting proper-divisor copies produces an
integral family `U_n` with a single nonzero channel.  On the manuscript
support `n ≥ 2`, the second channel forces an extra factor of `12` in the
moment, so annihilating channels through `D` yields `12 L_D ∣ M`.

No declaration here constructs a cofinal nonintegrality family or decides
rationality of the factorial-gap series.
-/


open Finsupp

/-! ## Linearity of the Finsupp channel presentation -/

open ErdosProblems.Erdos68

theorem ErdosProblems.Erdos68.factorialMoment_smul (z : ℤ) (f : ℕ →₀ ℤ) :
    factorialMoment (z • f) = z * factorialMoment f := by sorry
