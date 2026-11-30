-- Prove2me | Theorems.hex_87.hex_05.Thm_IITTensorNetwork_vnEntropy_of_isHermitian
-- name    : IITTensorNetwork.vnEntropy_of_isHermitian
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:24:54.769769+00:00
-- url     : https://prove2.me/theorems/87057b18-66b9-4d4f-a79b-b8aae2fecb17
-- title:
--   VnEntropy of isHermitian
-- statement:
--   Formal statement of `IITTensorNetwork.vnEntropy_of_isHermitian` from the Aether Catalog (Novelty). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem IITTensorNetwork.vnEntropy_of_isHermitian{A : Matrix n n ℂ} (h : A.IsHermitian) :
--       vnEntropy A = ∑ i, Real.negMulLog (h.eigenvalues i) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/IITTensorNetworkEntropy.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/IITTensorNetworkEntropy.lean#L179

-- Thm stub generated from Novelty/IITTensorNetworkEntropy.lean
import Mathlib
import Definitions.hex_19.hex_11.Def_Novelty_IITTensorNetworkEntropy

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

theorem IITTensorNetwork.vnEntropy_of_isHermitian{A : Matrix n n ℂ} (h : A.IsHermitian) :
    vnEntropy A = ∑ i, Real.negMulLog (h.eigenvalues i) := by sorry
