-- Prove2me | solution 1 for PRNGSeed.isSeedCompressible_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T22:54:47.033662+00:00
-- url     : https://prove2.me/submissions/9443bf69-95c5-485a-b8ae-fa345b579ec6

-- Sol generated from MachineLearning/PRNGSeedDetection.lean
import Mathlib
import Definitions.hex_ac.hex_26.Def_MachineLearning_PRNGBerlekampMassey
import Definitions.hex_e0.hex_83.Def_MachineLearning_PRNGCompressionBound
import Definitions.hex_59.hex_94.Def_MachineLearning_PRNGCompressionCore
import Definitions.hex_5b.hex_7f.Def_MachineLearning_PRNGSeedDetection
import Definitions.hex_38.hex_70.Def_MachineLearning_PRNGSeedRecoveryLFSR
import Theorems.hex_3f.hex_0a.Thm_PRNGSeed_lfsrRun_unitTap
/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Detecting Seed-Compressible Files and Routing Them

This file joins the two halves of the "PRNG-generated real-world data" question:
the *seed-recovery* theory of `MachineLearning.PRNGSeedRecoveryLFSR` and the
*counting limits* of `MachineLearning.PRNGCompressionBound`.

A file is modelled as `Bits N` (an `N`-bit string).  It is **`L`-seed
compressible** when some binary LFSR of order `L` — that is, `2L` bits of taps
and seed — emits it verbatim.

## Main results

* `seedCompressible_iff_decodable` — **the falsifiability gate**: a file is
  `L`-seed compressible *iff* a `2L`-bit program makes the fixed decoder
  `lfsrDecoder` output the file exactly, bit for bit.
* `KC_lfsrDecoder_le` — detection pays: such a file has description complexity
  at most `2L`, independently of its length `N`.
* `card_seedCompressible_le` — at most `4 ^ L` of the `2 ^ N` files are `L`-seed
  compressible: the detector's search space, and its false-positive budget.
* `seedCompressible_rare` — the seed-compressible fraction is `2 ^ (2L - N)`.
* `exists_not_seedCompressible` — as soon as `2L < N` the detector must reject
  something, so the classifier is not vacuous.
* `classifier_dichotomy` — for any decoder `D` at all there are files that are
  *neither* seed-compressible *nor* `d`-bit compressible by `D`: the router's
  two boxes ("seed-compressible" / "model-compressible") do not cover the space.
* `not_seedCompressible_and_hard_64` — a concrete instance of the dichotomy at
  `N = 64`, `L = 8`, `d = 4`.
* `card_seedCompressible_le_sharp` — the naive `4 ^ L` count is never tight:
  all zero-seed registers collapse to the same file.
* `isSeedCompressible_of_periodic` — a real corpus that the detector does catch:
  every `p`-periodic file is seed compressible with a `2p`-bit description.
* `detector_sound_from_2L_bits`, `lfsrBits_eq_of_agree_two_mul` — a `2L`-bit
  observation window is enough: fitting `2L` bits of an `L`-seed-compressible
  file forces exact reproduction of the whole file.

## Application keywords

PRNG detection, seed recovery, LFSR fingerprinting, Kolmogorov complexity,
compression benchmark, classifier
-/


open Finset PRNGCompression

open PRNGSeed

/-! ### Bits versus `GF(2)` -/



@[simp] lemma ofZ2_toZ2 (b : Bool) : ofZ2 (toZ2 b) = b := by
  cases b <;> decide


/-! ### The detector and its decoder -/










/-! ### How much data can possibly be seed-compressible -/







/-! ### A concrete corpus: periodic files are seed-compressible -/

/-- The binary repeating register reproduces its seed cyclically. -/
theorem lfsrBits_unitTap (p : ℕ) (hp : 0 < p) (init : Fin p → Bool) (n : ℕ) :
    lfsrBits p (fun i => ofZ2 (unitTap p i)) init n = init ⟨n % p, Nat.mod_lt _ hp⟩ := by
  have htap : (fun i : Fin p => toZ2 (ofZ2 (unitTap p i : ZMod 2))) = unitTap p := by
    funext i
    by_cases h : (i : ℕ) = 0 <;> simp [unitTap, ofZ2, toZ2, h]
  rw [lfsrBits, htap, lfsrRun_unitTap p hp]
  exact ofZ2_toZ2 _


/-! ### Sample complexity of detection over `GF(2)` -/





/-! ### Routing: the two boxes do not cover the space -/




open PRNGSeed in
theorem solution{N p : ℕ} (hp : 0 < p) (w : Bits N)
    (hper : ∀ i : Fin N, ∀ h : (i : ℕ) % p < N, w i = w ⟨(i : ℕ) % p, h⟩) :
    IsSeedCompressible N p w := by
  by_cases hpN : p ≤ N
  · refine ⟨fun i => ofZ2 (unitTap p i), fun j : Fin p => w ⟨(j : ℕ), lt_of_lt_of_le j.isLt hpN⟩, ?_⟩
    intro i
    rw [lfsrBits_unitTap p hp]
    have hlt : (i : ℕ) % p < N := lt_of_lt_of_le (Nat.mod_lt _ hp) hpN
    exact hper i hlt
  · -- if the period exceeds the file length the file is its own seed
    push_neg at hpN
    refine ⟨fun i => ofZ2 (unitTap p i), fun j : Fin p => if h : (j : ℕ) < N then w ⟨j, h⟩ else false, ?_⟩
    intro i
    rw [lfsrBits_unitTap p hp]
    have hiN : (i : ℕ) < p := lt_trans i.isLt hpN
    have hmod : (i : ℕ) % p = (i : ℕ) := Nat.mod_eq_of_lt hiN
    simp only [hmod, dif_pos i.isLt]
