-- Prove2me | Theorems.hex_ec.hex_6f.Thm_UntelegraphableEnc_lemma_1
-- name    : UntelegraphableEnc.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:02:31.540511+00:00
-- url     : https://prove2.me/theorems/ec6f6443-c385-5cf7-8ea5-d8f2f71cc4c0
-- title:
--   Lemma 1 — telegraphing attacks through entanglement-breaking channels have a classical form; c^N_{1→1}(Q|ℰ) = c^N_{1→1}(Q|ℳ)
-- statement:
--   **Lemma 1.** Let $\mathcal Q=(M,K,\pi,H,\{\sigma^k_m\})$ be a QECM.
--
--   (a) If $\mathcal A=(M_0,B,\{P^k_m\},\Phi)$ is a 1-to-1 $N$-message cloning attack where $\Phi$ is an entanglement-breaking channel, then there exist a finite set $X$, probability distributions $p(\cdot|x,k)$ over $M_0$ (measurable in $k$) and a POVM $\{P_x\}_{x\in X}$ on $H$ such that
--   $$c^N_{1\to1}(\mathcal Q|\mathcal A)=\int_K\frac1N\sum_{m\in M_0}\sum_{x\in X}p(m|x,k)\operatorname{Tr}[P_x\sigma^k_m]\,d\pi(k).$$
--   (b) Conversely, for any finite $X$, $M_0\subseteq M$ of size $N$, probability distributions $p(\cdot|x,k)$ over $M_0$ measurable in $k$, and POVM $\{P_x\}_{x\in X}$ on $H$, there is a 1-to-1 $N$-message cloning attack with message set $M_0$ whose channel is a measurement channel and for which the same equality holds.
--
--   (c) Hence $c^N_{1\to1}(\mathcal Q|\mathcal E)=c^N_{1\to1}(\mathcal Q|\mathcal M)$ for every $N$, where $\mathcal E$ is the class of entanglement-breaking channels.
--
--   Here $\mathcal Q$ satisfies the side conditions of Definition 2 (probability measure, states, measurable ciphertexts); entanglement breaking is the standard definition ($(\mathrm{id}\otimes\Phi)(\rho)$ separable for every state $\rho$).
--
--   Differences from the source:
--   - encoding: "there exists a set $X$" / "for any set $X$" → $X=\{0,\dots,\ell-1\}$ for some $\ell\in\mathbb N$; reason: a POVM is a finite family (Section 2, p. 8), so $X$ is finite
--   - reading: distributions $p(\cdot|x,k)$ with no measurability stated → measurable in $k$ (a conclusion of (a), a hypothesis of (b)); reason: the integral over keys must be defined; in (a) the paper's $p(m|x,k)=\operatorname{Tr}[P^k_m\sigma_x]$ is measurable
--   - reading: entanglement-breaking channel (not defined in the paper) → $(\mathrm{id}_k\otimes\Phi)(\rho)$ separable for every $k$ and every state $\rho$; reason: the standard definition; the measure-and-prepare form used in the proof is a theorem
--   - reading: ℳ, "the set of all measurement channels" (not defined further) → channels $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ of the receivers' space; reason: the form used in the converse of Lemma 1 (p. 11); a product basis so that every receiver holds a classical outcome
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Lemma 1, p. 11

import Mathlib
import Definitions.hex_da.hex_8c.Def_UntelegraphableEnc_QECM

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Lemma 1** (arXiv:2510.00903v1, Lemma 1, p. 11). Let `Q = (M, K, π, H, {σ^k_m})` be a QECM.
If `A = (M_0, B, {P^k_m}, Φ)` is a 1-to-1 `N`-message cloning attack where `Φ` is an
entanglement-breaking channel, then there exist a finite set `X`, probability distributions
`p(·|x, k)` over `M_0` and a POVM `{P_x}_{x ∈ X}` on `H` such that
`c^N_{1→1}(Q|A) = ∫_K (1/N) Σ_{m ∈ M_0} Σ_{x ∈ X} p(m|x, k) Tr[P_x σ^k_m] dπ(k)`.
Conversely, for any such `X`, `M_0 ⊆ M` of size `N`, `p(·|x, k)` and `{P_x}`, there is a 1-to-1
`N`-message cloning attack whose channel is a measurement channel and for which the same equality
holds. It follows that `c^N_{1→1}(Q|ℰ) = c^N_{1→1}(Q|ℳ)`.

`X = Fin ℓ`; the distributions `p(·|x, k)` are measurable in `k`. -/
theorem lemma_1 (Q : QECM) (hQ : IsQECM Q) :
    (∀ (N : ℕ) (A : AttackData Q 1 1), IsCloningAttack N ebChannels A →
      ∃ (ℓ : ℕ) (p : Fin ℓ → Q.K → Q.M → ℝ) (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ),
        (∀ x k, (∀ m ∈ A.M0, 0 ≤ p x k m) ∧ ∑ m ∈ A.M0, p x k m = 1) ∧
        (∀ x m, Measurable fun k => p x k m) ∧ IsPOVM Px ∧
        cloningProb A = ∫ k, (N : ℝ)⁻¹ * ∑ m ∈ A.M0, ∑ x, p x k m * ((Px x * Q.σ k m).trace).re ∂Q.π) ∧
    (∀ (N ℓ : ℕ) (M0 : Finset Q.M) (p : Fin ℓ → Q.K → Q.M → ℝ) (Px : Fin ℓ → Matrix Q.ι Q.ι ℂ),
      M0.card = N → (∀ x k, (∀ m ∈ M0, 0 ≤ p x k m) ∧ ∑ m ∈ M0, p x k m = 1) →
      (∀ x m, Measurable fun k => p x k m) → IsPOVM Px →
      ∃ A : AttackData Q 1 1, IsCloningAttack N measChannels A ∧ A.M0 = M0 ∧
        cloningProb A = ∫ k, (N : ℝ)⁻¹ * ∑ m ∈ M0, ∑ x, p x k m * ((Px x * Q.σ k m).trace).re ∂Q.π) ∧
    (∀ N : ℕ, cloningValue Q N 1 1 ebChannels = cloningValue Q N 1 1 measChannels) := by sorry

end UntelegraphableEnc
