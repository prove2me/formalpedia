-- Prove2me | solution 1 for PRNGCompression.codeNat_injective
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T22:26:17.84391+00:00
-- url     : https://prove2.me/submissions/ea2f8c04-fdc3-4963-b31c-de526caa381f

-- Sol generated from MachineLearning/PRNGCompressionCore.lean
import Mathlib
import Definitions.hex_59.hex_94.Def_MachineLearning_PRNGCompressionCore
/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Counting Core for Lossless Compression: the Pigeonhole Bound

This module develops, from first principles, the counting machinery behind the
classical statement that *no lossless code can shorten all inputs*.  It is the
foundation for the negative result about pseudo-random number generators
(`MachineLearning.PRNGCompressionBound`): a PRNG is just another decompressor,
and every decompressor obeys the bounds proved here.

## Central Idea

A codeword is a finite bit string `List Bool`.  Reading a codeword as a binary
numeral *with a leading `1` prepended* gives an injection
`codeNat : List Bool → ℕ` with `2 ^ len ≤ codeNat l < 2 ^ (len + 1)`.
Hence there are fewer than `2 ^ (k+1)` codewords of length `≤ k`, and any
injective encoding of a set of size `2 ^ n` must use a codeword of length `≥ n`.

## Main Definitions

* `codeNat` — self-delimiting numeric index of a bit string
* `Bits n` — the type of `n`-bit strings, `Fin n → Bool`

## Main Results

* `codeNat_injective` — the numeric index of a bit string determines the string
* `card_short_le` — at most `2 ^ (k+1) - 1` inputs receive a codeword of length `≤ k`
* `exists_long_codeword` — pigeonhole: some `n`-bit string needs `≥ n` code bits
* `card_compressible_le` — at most a `2 ^ (1-d)` fraction of inputs can be
  compressed by `d` bits ("`d` bits of gain costs a factor `2 ^ d` of coverage")
* `card_bits` — `#(Bits n) = 2 ^ n`

## Application Keywords

lossless compression, pigeonhole bound, Kraft inequality, counting argument,
incompressibility, data compression limits
-/


open Finset

open PRNGCompression




lemma one_le_codeNat (l : List Bool) : 1 ≤ codeNat l := by
  induction l with
  | nil => simp [codeNat]
  | cons b t ih => simp [codeNat]; omega







open PRNGCompression in
theorem solution: Function.Injective codeNat := by
  intro l
  induction l with
  | nil =>
      intro l' h
      cases l' with
      | nil => rfl
      | cons b t =>
          exfalso
          have := one_le_codeNat t
          simp [codeNat] at h
          split at h <;> omega
  | cons b t ih =>
      intro l' h
      cases l' with
      | nil =>
          exfalso
          have := one_le_codeNat t
          simp [codeNat] at h
          split at h <;> omega
      | cons b' t' =>
          simp only [codeNat] at h
          have hb : b = b' := by
            by_contra hne
            cases b <;> cases b' <;> simp_all <;> omega
          subst hb
          have ht : codeNat t = codeNat t' := by
            cases b <;> simp at h <;> omega
          rw [ih ht]
