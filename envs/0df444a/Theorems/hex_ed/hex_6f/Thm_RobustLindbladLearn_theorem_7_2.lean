-- Prove2me | Theorems.hex_ed.hex_6f.Thm_RobustLindbladLearn_theorem_7_2
-- name    : RobustLindbladLearn.theorem_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:27.311711+00:00
-- url     : https://prove2.me/theorems/ed6f35b4-ebe2-58cf-a63b-f99fc2a7b0fd
-- title:
--   Theorem 7.2 — diamond-norm lower bound N ≥ Ω_k(n^k/(t_max²ε⋄²)) for adaptive product-Pauli protocols
-- statement:
--   Theorem 7.2 (Diamond-norm lower bound), arXiv:2606.23652v2, p. 42. Fix k ≥ 1. There is c > 0 (depending only on k) such that for every n ≥ k, ε⋄ > 0 and t_max > 0, with D = C(n, k), ζ = 4ε⋄/√D, Z_S = ⊗_{j ∈ S} Z_j, and for each sign vector v ∈ {±1}^{([n] choose k)} the Hamiltonian H_v = ζ Σ_{|S| = k} v_S Z_S and generator L_v(ρ) = −i[H_v, ρ] (no bound on ᾱ is imposed): every adaptive protocol with product-Pauli shots (Section 7) outputting L̂ with Pr_{L_v}[‖L̂ − L_v‖_⋄ ≤ ε⋄] ≥ 2/3 for every v uses N ≥ c n^k/(t_max² ε⋄²) samples.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: diamond norm ‖·‖⋄ → the published diamond (supremum of ‖(T ⊗ id)(X)‖₁/‖X‖₁ with an ancilla of the system dimension); reason: an ancilla of the system dimension attains the completely bounded trace norm; same value
--   - encoding: adaptive protocol with product-Pauli shots (Section 7) → AdProtocol (seeded randomness, product single-qubit inputs, times in [0, t_max], per-qubit Pauli bases, adaptive); reason: the access model of p. 40
--   - encoding: v ∈ {±1}^D, Ω_k(·) → v : {S // |S| = k} → Bool (sign −1 for true); one constant c depending only on k; reason: same packing
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Theorem 7.2, p. 42

import Mathlib
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Theorem 7.2 (Diamond-norm lower bound), arXiv:2606.23652v2, p. 42. Fix `k ≥ 1`. There is
`c > 0` (depending only on `k`) such that for every `n ≥ k`, `ε⋄ > 0` and `t_max > 0`, with
`D = C(n, k)`, `ζ = 4ε⋄/√D`, `Z_S = ⊗_{j ∈ S} Z_j`, and for each sign vector
`v ∈ {±1}^{([n] choose k)}` the Hamiltonian `H_v = ζ Σ_{|S| = k} v_S Z_S` and generator
`L_v(ρ) = −i[H_v, ρ]` (no bound on `ᾱ` is imposed): every adaptive protocol with product-Pauli
shots (Section 7) outputting `L̂` with `Pr_{L_v}[‖L̂ − L_v‖_⋄ ≤ ε⋄] ≥ 2/3` for every `v` uses
`N ≥ c n^k/(t_max² ε⋄²)` samples. -/
theorem theorem_7_2 (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), k ≤ n → ∀ (ε tmax : ℝ), 0 < ε → 0 < tmax →
      ∀ P : AdProtocol n (SOp n), P.Admissible tmax →
        (∀ v : {S : Finset (Fin n) // S.card = k} → Bool,
          2 / 3 ≤ adProb P
            (hamSuper ((((4 * ε / Real.sqrt (Nat.choose n k) : ℝ)) : ℂ) •
              ∑ S : {S : Finset (Fin n) // S.card = k},
                (if v S then (-1 : ℂ) else 1) • pm (zString S.1)))
            (fun Lh => diamond (Lh - hamSuper ((((4 * ε / Real.sqrt (Nat.choose n k) : ℝ)) : ℂ) •
              ∑ S : {S : Finset (Fin n) // S.card = k},
                (if v S then (-1 : ℂ) else 1) • pm (zString S.1))) ≤ ε)) →
        c * (n : ℝ) ^ k / (tmax ^ 2 * ε ^ 2) ≤ (P.N : ℝ) := by sorry

end RobustLindbladLearn
