-- Prove2me | Theorems.hex_e2.hex_ca.Thm_QuditUnruh_theorem_15
-- name    : QuditUnruh.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:05.581763+00:00
-- url     : https://prove2.me/theorems/e2ca722f-394b-5567-b385-d5ebf797833c
-- title:
--   Theorem 15 — the ensembles (84) maximize the private dynamic capacity formula of the $1\to k$ qudit cloner
-- statement:
--   For $d\ge2$, $k\ge1$ and $\lambda,\mu\ge0$ there is $\nu\in\Delta_d$ such that the ensemble (84) with parameter $\nu$ maximizes
--   $$I(YX;B)+\lambda[H(B|X)-H(E|X)]+\mu[H(B)-H(E|X)]$$
--   for $\mathrm{Cl}_{1\to k}$ (and its complement $S_k$) over all two-label ensembles $\{p_{X,Y}(x,y),\psi_{x,y}\}$ with pure $\psi_{x,y}$, i.e. it attains $P_{\lambda,\mu}(\mathrm{Cl}_{1\to k})$.
--
--   Differences from the source:
--   - reading: ν_1, …, ν_{d−1} and 1 − ν_1 − ⋯ − ν_{d−1} in (84) → one probability vector ν ∈ Δ_d, shifted cyclically; reason: same probability vector
--   - reading: "suffices to maximize the private dynamic capacity formula" (stated on p. 17 for a Hadamard channel N_H) → ∃ ν ∈ Δ_d, every valid pure two-label ensemble has objective ≤ that of ens84 ν, for the cloner; reason: attainment of the maximum without defining a real supremum; the cloner is Hadamard (proof of Theorem 10)
--   - encoding: two-label states ω with pure ψ_{x,y} → PrivEnsemble (finite alphabets Fin m, Fin l) with rank-one ρ_{x,y} = |v⟩⟨v| and FiniteEntropies; reason: this is the class of states; entropies of the finite-dimensional cloner are always finite
--   - encoding: I(X;B), I(A⟩BX), I(AX;B) (and I(YX;B), I(Y;B|X), I(Y;E|X)) of the classical-quantum state (11) / (24) → the same quantities expanded in conditional entropies, H(B|X) = Σ_x p_X(x) H(B)_{ρ_x}, I(A⟩BX) = H(B|X) − H(AB|X), I(AX;B) = H(A|X) + H(B) − H(AB|X); reason: standard identities for a classical register X (and Y); same values
--   - encoding: entropies of infinite-dimensional output states → matrices over a countable basis, von Neumann entropy in [0,∞] defined through spectral decompositions in an orthonormal basis of ℓ², and a state enters a region only when the entropies it uses are finite (FiniteEntropies); reason: Lean has no trace-class functional calculus; for every input of these channels the entropies are finite, so the finiteness clause excludes no state
--   - encoding: logarithm of unspecified base (base d in the figures) → natural logarithm (Real.log, Real.negMulLog with 0 log 0 = 0); reason: every region and point is linear in the entropies, so a change of base rescales both sides of each identity by the same factor
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Theorem 15, p. 17

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions
import Definitions.hex_5a.hex_87.Def_QuditUnruh_Tradeoff

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Theorem 15, p. 17:
"An ensemble of the following form suffices to maximize the private dynamic capacity formula of
a 1 → k universal qudit cloning channel: `(1/d)(|1⟩⟨1|^X ⊗ ψ_1^{YA'} + ⋯ + |d⟩⟨d|^X ⊗
ψ_d^{YA'})` (84) where `ψ_1^{YA'} = (1 − ν_1 − ⋯ − ν_{d−1})|1⟩⟨1|^Y ⊗ |1⟩⟨1|^{A'} +
ν_1|2⟩⟨2|^Y ⊗ |2⟩⟨2|^{A'} + ⋯ + ν_{d−1}|d⟩⟨d|^Y ⊗ |d⟩⟨d|^{A'}`, …, `ψ_d^{YA'} =
ν_1|1⟩⟨1|^Y ⊗ |1⟩⟨1|^{A'} + ν_2|2⟩⟨2|^Y ⊗ |2⟩⟨2|^{A'} ⋯ + (1 − ν_1 − ⋯ − ν_{d−1})|d⟩⟨d|^Y ⊗
|d⟩⟨d|^{A'}`."

p. 17: "`P_{λ,μ}(N_H) = max_ω I(YX;B)_ω + λ[H(B|X)_ω − H(E|X)_ω] + μ[H(B)_ω − H(E|X)_ω]`, where
`ω` is a state of the following form: `ω^{XYBE} ≡ ∑_{x,y} p_{X,Y}(x,y)|x⟩⟨x|^X ⊗ |y⟩⟨y|^Y ⊗
U_{N_H}(ψ_{x,y})`, … and the states `ψ_{x,y}` are pure."

Formalization: `ν_1, …, ν_{d−1}, 1 − ∑ ν_i` is one probability vector `ν ∈ Δ_d`; for every
`λ, μ ≥ 0` some ensemble (84) maximizes the objective over all two-label pure-state ensembles.
-/

namespace QuditUnruh

open PrivEnsemble

/-- **Theorem 15.** For `d ≥ 2`, `k ≥ 1` and `λ, μ ≥ 0` there is `ν ∈ Δ_d` whose ensemble (84)
maximizes the private dynamic capacity objective
`I(YX;B) + λ[H(B|X) − H(E|X)] + μ[H(B) − H(E|X)]` of `Cl_{1→k}` over all two-label pure-state
ensembles. -/
theorem theorem_15 (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (lam mu : ℝ) (hlam : 0 ≤ lam)
    (hmu : 0 ≤ mu) :
    ∃ ν ∈ stdSimplex ℝ (Fin d), ∀ S : PrivEnsemble (Fin d), S.IsValid → S.IsPure →
      FiniteEntropies (clonerV d k) S →
        privObj (clonerV d k) lam mu S ≤ privObj (clonerV d k) lam mu (ens84 d ν) := by sorry

end QuditUnruh
