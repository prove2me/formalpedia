-- Prove2me | Theorems.hex_e1.hex_2c.Thm_StatDiscrimInfo_claim_2
-- name    : StatDiscrimInfo.claim_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:19.991483+00:00
-- url     : https://prove2.me/theorems/e12c0489-b81a-519e-a396-43c07ae9a677
-- title:
--   Claim (2) in the proof of Theorem 1 — under p ≿_LR q, µ_p(·|s) first-order stochastically dominates µ_q(·|s)
-- statement:
--   **Claim (2) in the proof of Theorem 1.** Let $g$ be a garbling kernel from $\langle S',\pi'\rangle$ to $\langle S,\pi\rangle$ with $\langle S',\pi'\rangle$ MLR, and suppose $p\succsim_{LR}q$. For each $s\in S$, $s'\mapsto\mu_p(s'\mid s)$ first-order stochastically dominates $s'\mapsto\mu_q(s'\mid s)$: $\sum_{t'\le s'}\mu_p(t'\mid s)\le\sum_{t'\le s'}\mu_q(t'\mid s)$ for every $s'\in S'$.
--
--   Differences from the source:
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: MLR signal set S′ ⊂ ℝ → a finite type S′ with a linear order; reason: MLR uses only the order of the signals; every finite linear order is order-isomorphic to a finite subset of ℝ
--   - reading: first-order stochastic dominance of s′ ↦ µ_p(s′|s) over s′ ↦ µ_q(s′|s) → Σ_{t′ ≤ s′} µ_p(t′|s) ≤ Σ_{t′ ≤ s′} µ_q(t′|s) for every s′; reason: the standard CDF definition on a finite ordered set, as the proof's bars (CDFs) on p. 28 use it
--   - generalization: stated inside part (c), which also assumes A ⊂ 𝒜_M → no firm; reason: the claim does not involve A; the Lean statement specializes to the use in the proof
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Claim (2) in the proof of Theorem 1, Appendix B, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_c2.hex_00.Def_StatDiscrimInfo_JointSelections
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

namespace StatDiscrimInfo

/-- **Claim (2) in the proof of Theorem 1** (arXiv:2508.20053v3, Appendix B, p. 28). Let `g` be a
garbling kernel from `⟨S',π'⟩` to `⟨S,π⟩` with `⟨S',π'⟩` MLR. If `p ≿_LR q`, then for each `s ∈ S`, `s' ↦ µ_p(s'|s)` first-order stochastically dominates
`s' ↦ µ_q(s'|s)`:
`∑_{t' ⩽ s'} µ_p(t'|s) ⩽ ∑_{t' ⩽ s'} µ_q(t'|s)` for every `s' ∈ S'`. -/
theorem claim_2 {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S S' : Type*} [Fintype S] [Fintype S'] [LinearOrder S']
    (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g) (hMLR : IsMLR σ') (hpq : LRge p q) (s : S) :
    ∀ s' : S', ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond p σ' g s t' ≤
      ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond q σ' g s t' := by sorry

end StatDiscrimInfo
