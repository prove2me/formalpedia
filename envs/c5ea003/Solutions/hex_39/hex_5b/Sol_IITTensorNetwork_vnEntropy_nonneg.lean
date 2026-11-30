-- Prove2me | solution 1 for IITTensorNetwork.vnEntropy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T20:50:27.091324+00:00
-- url     : https://prove2.me/submissions/2d427d88-9239-4205-b9bd-850247b36afc

-- Sol generated from Novelty/IITTensorNetworkEntropy.lean
import Mathlib
import Definitions.hex_19.hex_11.Def_Novelty_IITTensorNetworkEntropy
import Theorems.hex_38.hex_3e.Thm_IITTensorNetwork_sum_eigenvalues_eq_one
import Theorems.hex_d2.hex_d5.Thm_IITTensorNetwork_sum_negMulLog_nonneg
import Theorems.hex_87.hex_05.Thm_IITTensorNetwork_vnEntropy_of_isHermitian

/-! # Entropy toolkit for integrated information of tensor network states

This file provides the entropic infrastructure used by the formalization of
Tononi's Integrated Information Theory (IIT) in terms of tensor network states.

We work with Shannon entropy of a finite probability vector and with the von
Neumann entropy of a Hermitian complex matrix, defined through the eigenvalues
supplied by Mathlib's spectral theorem.  The main results are

* `sum_negMulLog_le_log_card_support` : Shannon entropy is bounded by the
  logarithm of the size of the support (the "maximal entropy" bound);
* `sum_negMulLog_eq_zero_iff` : entropy vanishes exactly for point masses;
* `vnEntropy_le_log_rank` : von Neumann entropy of a positive semidefinite
  matrix of unit trace is at most the logarithm of its rank;
* `vnEntropy_eq_zero_iff_rank_eq_one` : the von Neumann entropy vanishes iff the
  state is pure (rank one);
* `vnEntropy_smul_one` : the entropy of a flat (maximally mixed) spectrum.
-/

open Finset

open IITTensorNetwork

/-! ## Shannon entropy of a finite probability vector -/


variable {ι : Type*} [Fintype ι]










/-! ## Von Neumann entropy of a Hermitian matrix -/


variable {n : Type*} [Fintype n] [DecidableEq n]

open Matrix
open scoped ComplexOrder

















open IITTensorNetwork in
theorem solution{A : Matrix n n ℂ} (hA : A.PosSemidef) (htr : A.trace = 1) :
    0 ≤ vnEntropy A := by
  rw [vnEntropy_of_isHermitian hA.isHermitian]
  exact sum_negMulLog_nonneg hA.eigenvalues_nonneg (sum_eigenvalues_eq_one hA htr)
