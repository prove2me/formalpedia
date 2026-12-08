-- Prove2me | Theorems.hex_f1.hex_c3.Thm_MeloNoisyFermion_proposition_1
-- name    : MeloNoisyFermion.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:26.83348+00:00
-- url     : https://prove2.me/theorems/f1c3b081-50ed-5feb-95d8-8be0c5c040e7
-- title:
--   Proposition 1 — every even pure state of $m=1,2,3$ modes is a pure Gaussian state
-- statement:
--   Let $m\in\{1,2,3\}$ and let $\psi\in\mathbb C^{2^m}$ be a unit vector such that $|\psi\rangle\langle\psi|$ is even (commutes with the parity $C_{\rm all}$). Then $|\psi\rangle\langle\psi|$ is a pure Gaussian state.
--
--   Differences from the source:
--   - reading: "is Gaussian" for a pure state → IsPureGaussian (λ ∈ {±1}^m, either parity); reason: a pure state that is Gaussian is a pure Gaussian state (p. 4); even pure states of both parities are covered, as the proof for m = 3 uses C_all|ψ⟩⟨ψ| = ±|ψ⟩⟨ψ|
--   - encoding: even pure state |ψ⟩⟨ψ| → a unit vector ψ (star ψ ⬝ᵥ ψ = 1) whose projector vecMulVec ψ (star ψ) commutes with C_all; reason: a projector onto a state of fixed parity is an even operator (p. 3)
--   - reading: Gaussian states K exp(−i Σ β_ij c_i c_j), re-expressed in the standard form (4) with λ_j ∈ [−1, 1] (pp. 3–4) → IsGaussian: gaussState R λ = 2^{−m} ∏_k (I + i λ_k c̃_{2k−1} c̃_{2k}), c̃ = Rᵀc, R ∈ SO(2m), λ ∈ [−1, 1]^m (closed); IsPureGaussian: the same with λ ∈ {−1, 1}^m (both parities); reason: the exponential form gives only full-rank states, while the paper uses the standard form with λ_j = ±1 for its pure Gaussian states throughout (p. 4, Lemma 1, Definition 1); with λ_k of either sign, SO(2m) and O(2m) give the same set
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: even operator: a linear combination of products of an even number of Majorana operators (Eq. (1), p. 3) → IsEvenOp X: X commutes with C_all = i^m c_1 ⋯ c_2m; IsEvenState = density matrix (PSD, trace 1) that is even; reason: on the full operator algebra of ℂ^{2^m} the two notions coincide (the paper notes that even operators commute with C_all, p. 3, and odd monomials anticommute with it)
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Proposition 1, p. 6

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Proposition 1** (arXiv:1208.5334v3, p. 6): for `m = 1, 2, 3`, every even pure state
`|ψ⟩⟨ψ|` (a unit vector whose projector commutes with the parity `C_all`) is a pure Gaussian
state. -/
theorem proposition_1 {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) (ψ : Qubits m → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (heven : IsEvenOp (vecMulVec ψ (star ψ))) :
    IsPureGaussian (vecMulVec ψ (star ψ)) := by sorry

end MeloNoisyFermion
