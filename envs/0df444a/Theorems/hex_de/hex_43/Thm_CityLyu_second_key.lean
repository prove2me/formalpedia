-- Prove2me | Theorems.hex_de.hex_43.Thm_CityLyu_second_key
-- name    : CityLyu.second_key
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:33.013619+00:00
-- url     : https://prove2.me/theorems/de4367f0-d64c-53bf-b35a-b2ef903f2b6b
-- title:
--   Second preimages of short vectors under $s\mapsto As \bmod q$
-- statement:
--   Let $q\ge1$ and $A\in\mathbb{Z}_q^{n\times m}$. Among the $(2d+1)^m$ vectors $s\in[-d,d]^m$, at most $q^n$ have no other $s^\prime\in[-d,d]^m$ with $As^\prime=As \pmod q$. Hence a uniform $s\in[-d,d]^m$ has no second preimage with probability at most $q^n/(2d+1)^m$.
-- source:
--   cf. V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35; V. Lyubashevsky, Lattice Signatures Without Trapdoors, EUROCRYPT 2012, https://eprint.iacr.org/2011/537 — the pigeonhole lemma that a random short key has a second preimage (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- Second-preimage counting (pigeonhole). Among the `(2d+1)^m` vectors `s ∈ [-d, d]^m`, at most
`q^n` have no other vector `s' ∈ [-d, d]^m` with `A s' = A s (mod q)`. So a uniformly random short
secret column has a second preimage except with probability at most `q^n / (2d+1)^m`. -/
theorem CityLyu.second_key {n m q : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) :
    ((CityLyu.box m d).filter fun s =>
        ∀ s' ∈ CityLyu.box m d,
          A.mulVec (CityLyu.red q s') = A.mulVec (CityLyu.red q s) → s' = s).card ≤ q ^ n ∧
      CityLyu.prob (CityLyu.box m d) (fun s =>
        ∀ s' ∈ CityLyu.box m d,
          A.mulVec (CityLyu.red q s') = A.mulVec (CityLyu.red q s) → s' = s)
        ≤ (q : ℚ) ^ n / (2 * (d : ℚ) + 1) ^ m := by sorry
