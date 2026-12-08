-- Prove2me | Theorems.hex_db.hex_ab.Thm_QCloneFan_eq_129
-- name    : QCloneFan.eq_129
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:24.919591+00:00
-- url     : https://prove2.me/theorems/dbab8cae-d598-5956-9b16-fc82ca9cbcc4
-- title:
--   Eq. (129) — X⁽¹⁾ − √Γ X⁽²⁾ √Γ = CC†; positive γᵢ force linear independence of distinct states (corrected: C_ij = c_ij*)
-- statement:
--   Let `U(|Ψ_i⟩|Σ⟩|P₀⟩) = √γ_i |Ψ_i⟩|Ψ_i⟩|P₀⟩ + Σ_{j=1}^n c_{ij}|Φ^j⟩|P_j⟩` (128) for unit `Ψ_1, …, Ψ_n` (indices `0, …, n−1` here), a unitary `U`, a unit blank `Σ`, orthonormal probes `P_0, …, P_n`, unit `Φ^j` and `γ_i ≥ 0`. Then (129) `X^{(1)} − √Γ X^{(2)} √Γ = CC†` with `X^{(k)}_{ij} = ⟨Ψ_i|Ψ_j⟩^k`, `Γ = diag γ`, `C_{ij} = c_{ij}*`; and if every `γ_i > 0` and the states are pairwise distinct (a set of states), they are linearly independent.
--
--   Differences from the source:
--   - correction: (129) with C_{ij} = c_{ij} → C_{ij} = c_{ij}*; reason: the inner products of (128) give Σ_l c_{il}* c_{jl} = (C̄C̄†)_{ij}; with C_{ij} = c_{ij} the identity holds only up to transposition (conjugation of a Hermitian matrix)
--   - reading: "for generic positive definite Γ … only exists for linearly independent states" → every γ_i > 0 forces linear independence; reason: the Duan–Guo statement the paragraph concludes
--   - reading: a set of states {|Ψ_i⟩} (128) → the indexed family Ψ with Function.Injective Ψ in the linear-independence clause; reason: the elements of a set are distinct; an indexed family may repeat a state, which is linearly dependent yet cloned with γ = 1 by U(ΨΣP₀) = ΨΨP₀ (distinct elements); this excludes only repeated vectors
--   - encoding: |Φ^j_AB⟩, probes P_0, …, P_n → unit vectors Φ^j, orthonormal P_0, …, P_n (indices 0, …, n−1 for the states); reason: states and orthonormal probes as in (128)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. IV.A, Eq. (129), p. 34

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. IV.A, Eqs. (128)-(129)** (arXiv:1301.2956v4, p. 34; Duan and Guo). Let
`U(|Ψ_i⟩|Σ⟩|P₀⟩) = √γ_i |Ψ_i⟩|Ψ_i⟩|P₀⟩ + Σ_{j=1}^n c_{ij}|Φ^j⟩|P_j⟩` (128) for unit
`Ψ_1, …, Ψ_n` (indices `0, …, n−1` here), a unitary `U`, a unit blank `Σ`, orthonormal probes
`P_0, …, P_n`, unit `Φ^j` and `γ_i ≥ 0`. Then (129) `X^{(1)} − √Γ X^{(2)} √Γ = CC†` with
`X^{(k)}_{ij} = ⟨Ψ_i|Ψ_j⟩^k`, `Γ = diag γ`, `C_{ij} = c_{ij}*`; and if every `γ_i > 0` and the states
are pairwise distinct (a set of states), they are linearly independent. -/
theorem eq_129 {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] (n : ℕ)
    (Ψ : Fin n → H → ℂ) (hΨ : ∀ i, IsUnitVec (Ψ i))
    (U : Matrix ((H × H) × K) ((H × H) × K) ℂ) (hU : U ∈ Matrix.unitaryGroup ((H × H) × K) ℂ)
    (blank : H → ℂ) (hblank : IsUnitVec blank) (P : Fin (n + 1) → K → ℂ)
    (hP : ∀ j l, braket (P j) (P l) = if j = l then 1 else 0)
    (Φ : Fin n → H × H → ℂ) (hΦ : ∀ j, IsUnitVec (Φ j))
    (γ : Fin n → ℝ) (hγ : ∀ i, 0 ≤ γ i) (c : Matrix (Fin n) (Fin n) ℂ)
    (h128 : ∀ i, U *ᵥ (fun p => Ψ i p.1.1 * blank p.1.2 * P 0 p.2) =
      fun p => (Real.sqrt (γ i) : ℂ) * (Ψ i p.1.1 * Ψ i p.1.2 * P 0 p.2) +
        ∑ j, c i j * (Φ j p.1 * P j.succ p.2)) :
    let X : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k => Matrix.of fun i j => braket (Ψ i) (Ψ j) ^ k
    let G : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => (Real.sqrt (γ i) : ℂ)
    X 1 - G * X 2 * G = c.map (starRingEnd ℂ) * (c.map (starRingEnd ℂ))ᴴ ∧
    ((∀ i, 0 < γ i) → Function.Injective Ψ → LinearIndependent ℂ Ψ) := by sorry

end QCloneFan
