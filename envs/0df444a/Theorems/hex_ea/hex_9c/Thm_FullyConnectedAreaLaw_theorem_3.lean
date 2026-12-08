-- Prove2me | Theorems.hex_ea.hex_9c.Thm_FullyConnectedAreaLaw_theorem_3
-- name    : FullyConnectedAreaLaw.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:24.347568+00:00
-- url     : https://prove2.me/theorems/ea9c3f06-9044-539b-93cc-9ccd60d5ab56
-- title:
--   Theorem 3 — uniform H: S^{(α)}_{A,B}(Ω) ≤ (1/(1−α)) log 𝔆_α for 0 < α < 1
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Assume $H$ is uniform ($[H,P_\pi]=0$ for all $\pi\in S_n$). Then for every bipartition $\Lambda=A\cup B$ and every $0<\alpha<1$,
--   $$S^{(\alpha)}_{A,B}(|\Omega\rangle)\le\frac1{1-\alpha}\log\mathfrak C_\alpha,\qquad\mathfrak C_\alpha=(\tilde z+1)^{d-1}+4^{d-1}C_1^{2\alpha}\left[2+\frac{(2d)!}{(2\alpha C_2)^{2d}}\right],$$
--   with $\tilde z,C_1,C_2$ of Theorem 2. No assumption $n\ge n_0$ is made.
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - reading: constant spectral gap Δ = Ω(1) → any fixed Δ > 0, for every n > d; reason: 𝔆_α is explicit in Δ, so the asymptotic phrase only says that Δ does not depend on n
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Theorem 3, SI p. 20 (PDF 31)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_13.hex_f3.Def_FullyConnectedAreaLaw_Symmetric

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Theorem 3** (constant Rényi entanglement for uniform Hamiltonians). arXiv:2411.02140v3,
Theorem 3, SI p. 20 (PDF 31).

Standing model as in Lemma 2 with `H` uniform (`[H, P_π] = 0` for all `π ∈ S_n`, `n > d`). For
every bipartition `Λ = A ⊔ B` and every `0 < α < 1`:
`S^{(α)}_{A,B}(|Ω⟩) ≤ (1/(1 − α)) log 𝔆_α`, with
`𝔆_α = (z̃ + 1)^{d−1} + 4^{d−1} C₁^{2α} [2 + (2d)!/(2αC₂)^{2d}]` and `z̃`, `C₁`, `C₂` of Theorem 2. -/
theorem theorem_3 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (huni : IsUniform (ham h)) (A : Finset (Fin n)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    renyiEntropy α Ω A ≤ (1 / (1 - α)) * Real.log (frakC k d g0 g1 Δ α) := by sorry

end FullyConnectedAreaLaw
