-- Prove2me | Theorems.hex_df.hex_6a.Thm_QCatCVQC_theorem_17
-- name    : QCatCVQC.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:47.319709+00:00
-- url     : https://prove2.me/theorems/df6a5856-4fe1-5c7f-9722-09569da46acf
-- title:
--   Theorem 17 — X/Z-verifiable encoding of complex QMA witnesses
-- statement:
--   Let $V=U_T\cdots U_1$ be a complex QMA verifier with completeness $c$ and soundness $s$. The compiled real circuit $\tilde V$ satisfies:
--
--   (i) the prover maps $|\psi\rangle$ to $|\psi\rangle\otimes|{-Y}\rangle$ with $S^\dagger H$ on a fresh ancilla and prepares the history state $|\eta_{\tilde V}\rangle$ in $O(T)$ steps; every gate of $\tilde V$ is real, symmetric and has Pauli support in $\{I,X,Z\}$;
--
--   (ii) $\tilde V(|\psi\rangle|0\rangle^{\otimes k}|{-Y}\rangle)=(V|\psi\rangle|0\rangle^{\otimes k})|{-Y}\rangle$, and on a NO instance $\tilde V$ accepts every state of the witness and encoding-ancilla registers with probability at most $s$;
--
--   (iii) $H_{\tilde V}$ is a real combination of $I/X/Z$ strings;
--
--   (iv) the energy test of [MF16] uses only single-qubit $X$/$Z$ measurements and accepts $\rho$ with probability $\tfrac12-\mathrm{Tr}(H\rho)/(2D)$, $D=\sum_P|d_P|$;
--
--   (v) after in-place amplification to completeness $\ge1-\varepsilon$ and soundness $\le\varepsilon$, $\varepsilon=2^{-q(n)}$, with $T'$ compiled gates: the honest history state of one witness copy has energy $\le a=\varepsilon/(T'+1)$, every NO state has energy $\ge b=\Omega((1-\sqrt\varepsilon)/T'^3)$, $D$ is polynomial, $a<b$ for large $q$, and $c'\ge\tfrac12-\tfrac a{2D}$, $s'\le\tfrac12-\tfrac b{2D}$, $c'-s'\ge\tfrac{b-a}{2D}=1/\mathrm{poly}$.
--
--   Differences from the source:
--   - encoding: gates of the complex verifier → CNOT gates have distinct control and target (CGate.Valid); reason: well-formedness of a circuit
--   - reading: O(1) gates — namely S†H on a fresh ancilla → S†H|0⟩ = |−Y⟩; reason: the encoding gate identity
--   - reading: prepares the history state in O(T) steps → a universal C and at most C(T+1) unitaries each acting on at most 4 qubits mapping |ψ,0^k,−Y,0^{T'}⟩ to the history state; reason: 'steps' read as local gates
--   - reading: apply Marriott–Watrous amplification to V and compile V^amp → (v) for every complex verifier with completeness ≥ 1 − ε and soundness ≤ ε; reason: the amplification is Theorem 6 (quoted); (v) uses only these two properties
--   - reading: b = Ω((1 − √ε)/T'^3); D = poly; for sufficiently large q, a < b; c' − s' = 1/poly → universal C₁ > 0 with energy ≥ C₁(1 − √ε)/T'^3; universal C₂ with D ≤ C₂(T' + n + k + 1); for every polynomial size bound there are polynomials q, p' with a < b and (b − a)/(2D) ≥ 1/(p'(n)+1) when ε ≤ 2^{−q(n)}; reason: explicit quantifiers for the asymptotic notation
--   - encoding: the single-qubit Pauli energy test of [MF16] → sample P ∈ {I,X,Z}^r with probability |d_P|/D, measure qubits in X/Z bases, accept iff the eigenvalue of P has sign opposite to d_P; reason: the test as described on p. 70
--   - encoding: the unary-clock Kitaev Hamiltonian → kitaevH with unit weights; reason: the weights are not fixed by the paper
--   - encoding: (v) 'for sufficiently large q, a < b' and c' − s' ≥ (b − a)/(2D) = 1/poly, with T' the number of compiled gates → stated for verifiers with at least one gate (T' ≥ 1); reason: b = Ω((1 − √ε)/T'^3) is undefined at T' = 0 (an empty circuit); the Marriott–Watrous amplified verifier has gates; a nondegeneracy condition that only excludes the undefined case
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 68-69 (PDF 71-72), Theorem 17; pp. 70-74, proof

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

/-- **Theorem 17 (X/Z-verifiable encoding of complex QMA witnesses)** (arXiv:2602.09282v2, pp. 68–69,
PDF 71–72). Let `V = U_T ⋯ U_1` be a complex QMA verifier (gates `H, T, CNOT, X, Z`; `n` witness qubits,
`k` ancillas, acceptance on qubit `0`) with completeness `c` and soundness `s`. The compiled real circuit
`\tilde V` satisfies:
(i) the prover maps `|ψ⟩` to `|ψ⟩ ⊗ |−Y⟩` with `S†H` on a fresh ancilla and prepares the history state
    `|η_{\tilde V}⟩` in `O(T)` local steps; every gate of `\tilde V` is real, symmetric and Y-free;
(ii) `\tilde V(|ψ⟩|0⟩^k|−Y⟩) = (V|ψ⟩|0⟩^k)|−Y⟩`, and on a NO instance (`P_V ≤ s`) `\tilde V` accepts every
    state of the witness and encoding-ancilla registers with probability at most `s`;
(iii) the Kitaev Hamiltonian `H_{\tilde V}` is a real combination of `I`, `X`, `Z` strings;
(iv) the Morimae–Fitzsimons energy test applies with single-qubit `X`/`Z` measurements: it accepts `ρ`
    with probability `½ − Tr(Hρ)/(2D)`, `D = Σ_P |d_P|`;
(v) for an (amplified) verifier with completeness `≥ 1 − ε` and soundness `≤ ε`, with `T'` compiled gates:
    the honest history state of one witness has energy `≤ a = ε/(T'+1)`, every state on a NO instance
    has energy `≥ b = Ω((1 − √ε)/T'³)`, `D` is polynomial, `a < b` once `ε = 2^{−q(n)}` for a large enough
    polynomial `q`, and the single-round test has `c' ≥ ½ − a/(2D)`, `s' ≤ ½ − b/(2D)`,
    `c' − s' ≥ (b − a)/(2D) = 1/poly(n)`.
The constants in `O(T)`, `Ω` and the polynomials are universal. -/
theorem theorem_17 :
    -- (i) efficient encoding: `S†H|0⟩ = |−Y⟩`, history state in `O(T)` local steps
    (matSdag * matH) *ᵥ ket false = minusY ∧
    (∃ C : ℕ, ∀ (n k : ℕ) (gs : List (CGate (n + k))), (∀ g ∈ gs, g.Valid) →
      ∃ Us : List (Matrix (Bits (n + k + 1 + (compileC gs).length))
          (Bits (n + k + 1 + (compileC gs).length)) ℂ),
        Us.length ≤ C * (gs.length + 1) ∧
        (∀ U ∈ Us, IsLocal 4 U ∧ U ∈ Matrix.unitaryGroup _ ℂ) ∧
        ∀ ψ : Bits n → ℂ, IsUnitVec ψ →
          Us.foldl (fun v U => U *ᵥ v)
              (withClock (n + k) (compileC gs).length (withAnc (padZeros n k ψ) minusY) 0) =
            historyState n k (compileC gs) ψ) ∧
    (∀ (n k : ℕ) (gs : List (CGate (n + k))), (∀ g ∈ gs, g.Valid) → 0 < n + k →
      -- (i) every compiled gate is real, symmetric, Y-free
      (∀ g ∈ compileC gs, IsRealMat (g.mat (le_refl (n + k + 1))) ∧
        (g.mat (le_refl (n + k + 1)))ᵀ = g.mat (le_refl (n + k + 1)) ∧ YFree (g.mat (le_refl (n + k + 1)))) ∧
      -- (ii) correctness and soundness of the compilation
      (∀ ψ : Bits n → ℂ, rcircMat (le_refl (n + k + 1)) (compileC gs) *ᵥ withAnc (padZeros n k ψ) minusY =
        withAnc (circMat (le_refl (n + k)) gs *ᵥ padZeros n k ψ) minusY) ∧
      (∀ h0 : 0 < n + k, ∀ s : ℝ, (∀ ψ, IsUnitVec ψ → PV n k gs h0 ψ ≤ s) →
        ∀ χ : Bits n × Bool → ℂ, IsUnitVec χ → PVtilde n k gs h0 χ ≤ s) ∧
      -- (iii) X/Z-only Kitaev Hamiltonian
      (∀ h0 : 0 < n + k, InRealIXZSpan (kitaevH n (n + k) (compileC gs) (Nat.le_add_right n k) h0)) ∧
      -- (iv) X/Z measurement sufficiency of the energy test
      (∀ h0 : 0 < n + k, ∀ ρ, IsDensity ρ →
        let H := kitaevH n (n + k) (compileC gs) (Nat.le_add_right n k) h0
        energyTestAcc H ρ = 1 / 2 - accProb H ρ / (2 * pauliWeight H))) ∧
    -- (v) one-copy verification after amplification
    (∃ (C₁ : ℝ) (C₂ : ℕ), 0 < C₁ ∧
      (∀ (n k : ℕ) (gs : List (CGate (n + k))) (hgs : ∀ g ∈ gs, g.Valid) (h0 : 0 < n + k) (ε : ℝ),
        0 ≤ ε → ε < 1 →
        let H := kitaevH n (n + k) (compileC gs) (Nat.le_add_right n k) h0
        let T' := (compileC gs).length
        let D := pauliWeight H
        let a := ε / (T' + 1)
        let b := C₁ * (1 - Real.sqrt ε) / (T' : ℝ) ^ 3
        (∀ ψ, IsUnitVec ψ → 1 - ε ≤ PV n k gs h0 ψ →
          expect H (historyState n k (compileC gs) ψ) ≤ a ∧
          1 / 2 - a / (2 * D) ≤ energyTestAcc H (proj (historyState n k (compileC gs) ψ))) ∧
        ((∀ ψ, IsUnitVec ψ → PV n k gs h0 ψ ≤ ε) → ∀ ρ, IsDensity ρ →
          b ≤ accProb H ρ ∧ energyTestAcc H ρ ≤ 1 / 2 - b / (2 * D)) ∧
        D ≤ C₂ * (T' + n + k + 1)) ∧
      ∀ pT : Polynomial ℕ, ∃ pq p' : Polynomial ℕ, ∀ (n k : ℕ) (gs : List (CGate (n + k))),
        (∀ g ∈ gs, g.Valid) → ∀ h0 : 0 < n + k, 1 ≤ gs.length → gs.length ≤ pT.eval n →
          n + k ≤ pT.eval n →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 ^ (pq.eval n) →
          let H := kitaevH n (n + k) (compileC gs) (Nat.le_add_right n k) h0
          let T' := (compileC gs).length
          let a := ε / (T' + 1)
          let b := C₁ * (1 - Real.sqrt ε) / (T' : ℝ) ^ 3
          a < b ∧ 1 / (((p'.eval n : ℕ) : ℝ) + 1) ≤ (b - a) / (2 * pauliWeight H)) := by sorry

end QCatCVQC
