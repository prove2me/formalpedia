-- Prove2me | Theorems.hex_e2.hex_65.Thm_MmsApsXos_theorem_C_6
-- name    : MmsApsXos.theorem_C_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:48.341572+00:00
-- url     : https://prove2.me/theorems/e265352a-873d-51dc-a958-ff339e672ed5
-- title:
--   α-APS allocations w.p. 1 − 1/n for small items, α ∈ [3/11, ρ)
-- statement:
--   Let $\rho\approx0.2767738$ be the root below $1/3$ of $2(12\rho-3)\ln(3\rho)=(1-3\rho)(3\ln3-4)$. For every $\alpha\in[3/11,\rho)$ there is $n_\alpha$ such that for all $n\ge n_\alpha$: for every instance of $m$ goods and $n$ agents with XOS valuations and APS-partitions (entitlement $1/n$) satisfying Lemma A.2 and Claim A.1, there is a probability distribution over allocations under which, with probability at least $1-1/n$, every agent receives $v_i(P_i)\ge\alpha\cdot\mathrm{APS}(M,v_i,1/n)$.
--
--   Differences from the source:
--   - reading: ρ satisfying 2(12ρ−3)ln(3ρ) = (1−3ρ)(3 ln 3 − 4) → the same equation together with ρ < 1/3; reason: the equation also has the degenerate root ρ = 1/3 (both sides vanish); the paper means the root ρ ≈ 0.2767738 (p. 4; Theorem B.1's α*, whose defining fraction excludes 1/3)
--   - reading: there exists an allocation algorithm that with probability 1 − 1/n produces an allocation → there is a distribution over allocations giving the success event probability ≥ 1 − 1/n; reason: an allocation algorithm's output is a distribution over allocations; 'with probability 1 − 1/n' is a lower bound
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
--   - encoding: item set M, allocation (P_1,…,P_n) of M → items Fin m with M = univ, allocation a labelling P : Fin m → Fin n; reason: Lean convention; every finite item set and every partition of it into n labelled parts is covered
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem C.6, p. 52

import Mathlib
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic
import Definitions.hex_b7.hex_af.Def_MmsApsXos_NormalForm

namespace MmsApsXos

/-- **Theorem C.6** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem C.6,
p. 52). Let `ρ` satisfy `2(12ρ − 3) ln(3ρ) = (1 − 3ρ)(3 ln 3 − 4)`. For every `α ∈ [3/11, ρ)` there
is `n_α` such that for all `n ≥ n_α`: for every instance of `m` goods and `n` agents with XOS
valuations and APS-partitions satisfying Lemma A.2 and Claim A.1, there is an allocation
algorithm that with probability `1 − 1/n` produces an allocation where each agent receives at
least an `α`-fraction of her APS.

**Formalization Note.** As Theorem C.4 (a distribution over allocations, success probability at
least `1 − 1/n`; normal-form APS-partitions with entitlement `1/n`; small items). `ρ` is the root
`≈ 0.2767738` of the equation (p. 4), selected by `ρ < 1/3`: the equation's other root `ρ = 1/3`
is degenerate (both sides vanish). -/
theorem theorem_C_6 (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n →
      ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
      ∀ lam : Fin n → Finset (Fin m) → ℝ,
        (∀ i, IsNormalAPSPartition Finset.univ (v i) (1 / (n : ℝ)) (lam i)) →
        (∀ i, SmallItems Finset.univ (v i) α) →
        ∃ μ : PMF (Fin m → Fin n), ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
          μ.toOuterMeasure
            {P | ∀ i, α * AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) (v i) Finset.univ ≤
              v i (AnyPriceShare.Bidding.allocBundle P i)} := by sorry

end MmsApsXos
