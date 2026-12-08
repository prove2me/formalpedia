-- Prove2me | Theorems.hex_f2.hex_53.Thm_QaryBPQM_lemma_6
-- name    : QaryBPQM.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:16.833112+00:00
-- url     : https://prove2.me/theorems/f2534a55-857b-5f75-899b-b363b956ff9e
-- title:
--   Lemma 6 — the eigen list sums to $q$
-- statement:
--   Let $q\ge2$ and let $W:u\mapsto|\psi_u\rangle\langle\psi_u|$ be a symmetric $q$-ary pure-state channel (unit vectors $\psi_u$ with circulant Gram matrix $G$) with eigen list $\lambda=[\lambda_0,\dots,\lambda_{q-1}]$. Then
--   $$\sum_{u\in[q]}\lambda_u=q .$$
--
--   Consequently $\mu_j=\lambda_j/q$ is a probability distribution on $[q]$, the normalized eigen list.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 6 (PDF p. 2)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 6 (PDF p. 2): the eigen list of the Gram matrix of a symmetric q-ary
PSC sums to `q`: `Σ_{u ∈ [q]} λ_u = q`. -/
theorem lemma_6 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type} [Fintype ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) :
    ∑ u : ZMod q, lam u = q := by sorry

end QaryBPQM
