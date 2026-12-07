-- Prove2me | Theorems.hex_fa.hex_5b.Thm_AdessoEoF_eq_18
-- name    : AdessoEoF.eq_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:09.102487+00:00
-- url     : https://prove2.me/theorems/fa5bb3d5-4061-5d20-b8fe-6bdb4e67e243
-- title:
--   Eq. (18) — bisymmetric multimode Gaussian states: $E_F=E_F^G=E_F(\rho_{\rm core})$
-- statement:
--   Let $\rho$ be an $(m+n)$-mode Gaussian state ($m,n\ge1$; $m$ modes for Alice, $n$ for Bob) whose covariance matrix $V$ is invariant under all permutations of Alice's modes and of Bob's modes. Then
--
--   1. $E_F(\rho)=E_F^G(\rho)$, the multimode Gaussian entanglement of formation;
--   2. for every local Gaussian unitary reduction of $\rho$ to a two-mode core $\rho_{\rm core}$ tensored with $m+n-2$ uncorrelated local thermal modes, $E_F(\rho)=E_F(\rho_{\rm core})$.
--
--   The equality result extends to multimode states whose entanglement structure is that of a two-mode state.
--
--   Differences from the source:
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - reading: $E_F^G(V)$: the convex roof restricted to Gaussian pure ensembles → the covariance form $\inf\{g(\sqrt{\det\gamma_{p,A}}-\tfrac12):\gamma_p\text{ pure},\gamma_p\le V\}$ of Ref. [15], valued in $[0,\infty]$; reason: this is the characterization of Ref. [15] that the paper itself uses in Eq. (17)
--   - reading: a local Gaussian unitary equivalence $\rho\mapsto\rho_{\rm core}\otimes(\text{thermal modes})$ → local symplectic $S_A,S_B$ with $(S_A\oplus S_B)V(S_A\oplus S_B)^{\mathsf T}=V_{\rm core}\oplus\bigoplus_j\nu_jI_2$ ($\nu_j\ge\tfrac12$), and $\rho_{\rm core}$ any Gaussian state with covariance $V_{\rm core}$, the core on Alice's and Bob's first modes; reason: local Gaussian unitaries act on covariance matrices by local symplectic maps and Gaussian states are determined by their moments; mode labels can be permuted locally
--   - reading: the existence of the reduction (Ref. [43]) → clause 2 for every such reduction; reason: the existence is a quoted result and is not part of the claim
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 3, Eq. (18)

import Mathlib
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open Matrix

namespace AdessoEoF

/-- **Bisymmetric multimode Gaussian states, Eq. (18).** arXiv:2608.01909v3, p. 3. Let `ρ` be a
Gaussian state of `m + n` modes (`m, n ≥ 1`; `m` modes on Alice's side, `n` on Bob's) whose
covariance matrix `V` is bisymmetric. Then
1. `E_F(ρ) = E_F^G(ρ)` (multimode Gaussian entanglement of formation); and
2. for every local Gaussian unitary reduction of `ρ` to a two-mode core `ρ_core` (on Alice's first
   and Bob's first mode) tensored with `m + n − 2` uncorrelated local thermal modes — at the level
   of covariance matrices: local symplectic `S_A`, `S_B` with
   `(S_A ⊕ S_B) V (S_A ⊕ S_B)ᵀ = V_core ⊕ ⨁ ν_j I₂`, `ν_j ≥ 1/2` — and every Gaussian state
   `ρ_core` with covariance `V_core`, `E_F(ρ) = E_F(ρ_core)`. -/
theorem eq_18 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ρ : BiIdx (Fin m) (Fin n) → BiIdx (Fin m) (Fin n) → ℂ)
    (d : (Fin m × Fin 2) ⊕ (Fin n × Fin 2) → ℝ)
    (V : Matrix ((Fin m × Fin 2) ⊕ (Fin n × Fin 2)) ((Fin m × Fin 2) ⊕ (Fin n × Fin 2)) ℝ)
    (hρ : IsGaussianBi ρ d V) (hbisym : IsBisymmetricCM V) :
    EF ρ = EFGBi V ∧
    ∀ (SA : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) (SB : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
      (Vc : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (νA : Fin m → ℝ) (νB : Fin n → ℝ),
      SA * OmegaM (Fin m) * SAᵀ = OmegaM (Fin m) →
      SB * OmegaM (Fin n) * SBᵀ = OmegaM (Fin n) →
      (∀ j, 1 / 2 ≤ νA j) → (∀ j, 1 / 2 ≤ νB j) →
      fromBlocks SA 0 0 SB * V * (fromBlocks SA 0 0 SB)ᵀ =
        (fun x y => match x, y with
          | Sum.inl (a, r), Sum.inl (a', r') =>
              if a.val = 0 ∧ a'.val = 0 then Vc (Sum.inl r) (Sum.inl r')
              else if a = a' ∧ r = r' then νA a else 0
          | Sum.inl (a, r), Sum.inr (b', r') =>
              if a.val = 0 ∧ b'.val = 0 then Vc (Sum.inl r) (Sum.inr r') else 0
          | Sum.inr (b, r), Sum.inl (a', r') =>
              if b.val = 0 ∧ a'.val = 0 then Vc (Sum.inr r) (Sum.inl r') else 0
          | Sum.inr (b, r), Sum.inr (b', r') =>
              if b.val = 0 ∧ b'.val = 0 then Vc (Sum.inr r) (Sum.inr r')
              else if b = b' ∧ r = r' then νB b else 0) →
      ∀ (ρc : TwoModeIdx → TwoModeIdx → ℂ) (dc : Fin 2 ⊕ Fin 2 → ℝ), IsGaussian2 ρc dc Vc →
        EF ρ = EF ρc := by sorry

end AdessoEoF
