-- Prove2me | Theorems.hex_f7.hex_ff.Thm_QAlgorithms_GottesmanIntro_gv1592_isotropic_witness_v2
-- name    : QAlgorithms.GottesmanIntro.gv1592_isotropic_witness_v2
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-10T18:13:39.415349+00:00
-- url     : https://prove2.me/theorems/f7ffa3a0-2ebd-55df-986c-13b9ccbda411
-- title:
--   Quantum GV: isotropic subspace with no low-weight vectors in its orthogonal complement (v2 re-post; see OPENDEF-REPORT)
-- statement:
--   We describe the classical symplectic input to the quantum Gilbert-Varshamov bound. Write a vector of the binary symplectic space as a pair (a,b) of binary words of length n, with symplectic pairing given by the sum over coordinates of a_i b'_i + b_i a'_i, and weight given by the number of coordinates where at least one component is nonzero. Under the hypothesis that the sum of 3^j choose(n,j) over j<d, multiplied by 2^k, is at most 2^n, we claim that there exists a subspace S of dimension n-k which is isotropic for the symplectic pairing and such that every nonzero vector orthogonal to all of S has weight at least d. This is the usual greedy/random stabilizer counting statement: one chooses the generators successively inside the symplectic orthogonal complement of those already chosen, discarding at each step at most half of the remaining low-weight vectors, so after n-k steps the hypothesis guarantees that no low-weight vector remains in the orthogonal complement. This statement is the classical core of Gottesman Theorem 4(1); the quantum code is then obtained from S by stabilizer theory in a separate lemma.
-- source:
--   D. Gottesman, An Introduction to Quantum Error Correction and Fault-Tolerant Quantum Computation, https://arxiv.org/abs/0904.2557v1, p.7, Theorem 4, equation (36)

import Definitions.hex_93.hex_08.Def_QAlgorithms_Defs_FTCircuit
set_option autoImplicit false
open QAlgorithms QAlgorithms.Stabilizer
open scoped Matrix
open scoped BigOperators

namespace QAlgorithms.GottesmanIntro
theorem gv1592_isotropic_witness_v2 (n k d : ℕ) (hd : 1 ≤ d)
    (h : (∑ j ∈ Finset.range d, 3 ^ j * n.choose j) * 2 ^ k ≤ 2 ^ n) :
    ∃ S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      (∀ u ∈ S, ∀ v ∈ S, Finset.sum Finset.univ (fun q : Fin n => u.1 q * v.2 q + u.2 q * v.1 q) = 0) ∧
      Module.finrank (ZMod 2) S = n - k ∧
      ∀ u : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (∀ v ∈ S, Finset.sum Finset.univ (fun q : Fin n => u.1 q * v.2 q + u.2 q * v.1 q) = 0) → u ≠ 0 →
        d ≤ (Finset.univ.filter fun q => u.1 q ≠ 0 ∨ u.2 q ≠ 0).card := by sorry
end QAlgorithms.GottesmanIntro
