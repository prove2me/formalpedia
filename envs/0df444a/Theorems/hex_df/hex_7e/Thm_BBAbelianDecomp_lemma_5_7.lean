-- Prove2me | Theorems.hex_df.hex_7e.Thm_BBAbelianDecomp_lemma_5_7
-- name    : BBAbelianDecomp.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:07.318483+00:00
-- url     : https://prove2.me/theorems/df7e4e4f-42cf-5a5b-a3bf-a4217571f58d
-- title:
--   Lemma 5.7 — under $\langle a_j\rangle=H^+$, $\tau:P^\perp\to K_\Theta^\perp$ is a group isomorphism
-- statement:
--   Assume that $\langle a_1,\dots,a_d\rangle=H^+$, and let $(\eta,p,q)\in P^\perp$. Then:
--   1. Equation (46) has a unique solution $\xi$;
--   2. $\Delta q_l\in\mathbb Z$ for $1\le l\le b$;
--   3. the vector $(\eta,\xi,\Delta q)$ of Equation (47) defines an element of $K_\Theta^\perp$.
--
--   The resulting map $\tau:P^\perp\to K_\Theta^\perp$ is a group isomorphism. Hence $\tau$ maps a uniform character of $P^\perp$ to a uniform character of $K_\Theta^\perp$.
--
--   The lemma converts the joint samples into uniform characters of the coordinate group $F$. Their common kernel gives an integer presentation of $H_{k+1}$.
--
--   Differences from the source:
--   - generalization: the Section 5.1 setup: coefficients α_{j,i}, β_{j,l} ∈ [0, 2^{2n}) and the threshold N_i ≤ B < M_i → arbitrary integer coefficients and arbitrary valid decompositions H_k = H^− ⊕ H^+ (no threshold); reason: the lemma does not use the range of the coefficients or the threshold; the source setup is a special case
--   - encoding: τ is a group isomorphism; hence uniform maps to uniform → τ is additive on P^⊥ and a bijection from P^⊥ onto K_Θ^⊥ (Set.BijOn); the uniform clause is the bijectivity; reason: the same statement for subsets of the label groups; a bijection maps the uniform law to the uniform law
--   - encoding: Δq_l ∈ ℤ for q_l ∈ 𝕋 → Δ · q_l = 0 in 𝕋; reason: the same statement on classes mod 1
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 5.7, p. 45 (PDF 45)

import Mathlib
import Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Lemma 5.7, p. 45 (PDF 45). Assume `⟨a_1, …, a_d⟩ = H^+`. For every
`(η, p, q) ∈ P^⊥`, the system (46) has a unique solution `ξ`; `Δq_l ∈ ℤ` for every `l`; the vector
`τ(η, p, q) = (η, ξ, Δq)` of Equation (47) lies in `K_Θ^⊥`; and `τ : P^⊥ → K_Θ^⊥` is a group
isomorphism (additive and bijective), hence maps the uniform law on `P^⊥` to the uniform law on
`K_Θ^⊥`. -/
theorem lemma_5_7 (G : Type*) [AddCommGroup G] [Finite G] (S : ExtSetup G) (hS : S.Valid)
    (hA : S.Asub = S.Hplus) :
    (∀ c ∈ S.Pperp, ∃! ξ : S.CycPlus, S.Cong c.2 ξ) ∧
      (∀ c ∈ S.Pperp, ∀ l, S.Δ • c.2 (Sum.inr l) = 0) ∧
      (∀ c ∈ S.Pperp, S.tau c ∈ S.KThetaPerp) ∧
      Set.BijOn S.tau S.Pperp S.KThetaPerp ∧
      (∀ c ∈ S.Pperp, ∀ c' ∈ S.Pperp, S.tau (c + c') = S.tau c + S.tau c') := by sorry

end BBAbelianDecomp
