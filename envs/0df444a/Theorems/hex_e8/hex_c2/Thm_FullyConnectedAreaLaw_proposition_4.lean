-- Prove2me | Theorems.hex_e8.hex_c2.Thm_FullyConnectedAreaLaw_proposition_4
-- name    : FullyConnectedAreaLaw.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:22.678061+00:00
-- url     : https://prove2.me/theorems/e8c21614-4a57-5b41-bd59-6a92b67f9c87
-- title:
--   Proposition 4 — ‖Q_i H́_i P_i‖ ≤ (ḡ/λ₀)(2δ_Rob/Δ)^{1/2}(2^{2k+5/2} + 1 + 3/λ₀)
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Same setting as Lemma 3 (top eigenvectors $|0\rangle_j$ at every site, $\delta$ a robustness bound at every site, $\lambda_0$ at site $i$). For the on-site potential $\acute H_i$ (S.141):
--   $$\|Q_i\acute H_iP_i\|\le\delta_0:=\frac{\bar g}{\lambda_0}\left(\frac{2\delta}{\Delta}\right)^{1/2}\left(2^{2k+5/2}+1+\frac3{\lambda_0}\right).$$
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - encoding: |0⟩_i the Schmidt vector of largest coefficient across i|i^c (footnote *1, (S.65)) → e_i any unit vector maximizing ⟨e,ρ_i e⟩ (IsMeanField), quantified over every such choice; reason: the Schmidt vectors at i are the eigenvectors of ρ_i; when the top eigenvalue is degenerate every choice is covered
--   - generalization: δ_Rob (Definition 1) → any δ with IsRobustAt H Ω j δ at every site j; reason: δ_Rob bounds every local energy shift at every site, so δ = δ_Rob is an instance
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Proposition 4, SI p. 17 (PDF 28)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation
import Definitions.hex_a0.hex_63.Def_FullyConnectedAreaLaw_RE

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Proposition 4** (the mean-field vector is an approximate eigenvector of `H́_i`).
arXiv:2411.02140v3, Proposition 4, SI p. 17 (PDF 28).

Same setting as Lemma 3. For every site `i`:
`‖Q_i H́_i P_i‖ ≤ δ₀ := (ḡ/λ₀)(2δ/Δ)^{1/2}(2^{2k+5/2} + 1 + 3/λ₀)`. -/
theorem proposition_4 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (e : Fin n → Fin d → ℂ) (hmf : IsMeanField Ω e)
    (δ : ℝ) (hrob : ∀ j : Fin n, IsRobustAt (ham h) Ω j δ) (i : Fin n) :
    opNorm (Qproj e i * reSite e h i * Pproj e i) ≤
      (gbar g0 g1 / lambda0 Ω e i) * Real.sqrt (2 * δ / Δ) *
        ((2 : ℝ) ^ (2 * (k : ℝ) + 5 / 2) + 1 + 3 / lambda0 Ω e i) := by sorry

end FullyConnectedAreaLaw
