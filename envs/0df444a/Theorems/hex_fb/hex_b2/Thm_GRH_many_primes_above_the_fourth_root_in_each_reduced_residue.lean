-- Prove2me | Theorems.hex_fb.hex_b2.Thm_GRH_many_primes_above_the_fourth_root_in_each_reduced_residue
-- name    : GRH.many_primes_above_the_fourth_root_in_each_reduced_residue
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T17:46:13.245623+00:00
-- url     : https://prove2.me/theorems/fbb22e9d-de85-5298-886f-7121a7d99c41
-- title:
--   Many ordinary primes above the fourth-root cutoff in every reduced class
-- statement:
--   For each positive modulus q and fixed positive integer p, all sufficiently large u satisfy u ≤ 4pφ(q)(1+log(u+1)) times the number of primes in (floor(sqrt(u)),floor(u/p)] in each reduced residue class. The threshold is simultaneous for the reduced classes.
-- source:
--   Formalized for the centered Möbius progression theorem and its balanced-factor estimate on Prove2Me. Uses the accepted logarithmic progression envelope and prime-power excess lemmas. Their sources are https://prove2.me/submissions/d405988c-be4b-483c-878b-b7db9bad692e and Mathlib’s Chebyshev bound.

import Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.FactorialMoebius

theorem GRH.many_primes_above_the_fourth_root_in_each_reduced_residue (q : ℕ) [NeZero q] (p : ℕ) (hp : 0<p) :
    ∀ᶠ u : ℕ in atTop, ∀ a : (ZMod q)ˣ,
      (u:ℝ) ≤ 4*(p:ℝ)*(q.totient:ℝ)*(1+Real.log ((u:ℝ)+1))*
        ((primeBlock (a:ZMod q) u.sqrt (u/p)).card:ℝ) := by sorry
