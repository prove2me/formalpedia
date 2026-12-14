-- Prove2me | Theorems.hex_e3.hex_c5.Thm_PauliPureTomo_lemma_11
-- name    : PauliPureTomo.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:14.265199+00:00
-- url     : https://prove2.me/theorems/e3c5d0cc-65c1-5891-83b7-084084109118
-- title:
--   Lemma 11 (corrected: accuracy grid $E$) — sufficient samples for a node
-- statement:
--   There are constants $C_0$ and $c>0$ such that, if the constant $C$ of Algorithm 1 satisfies $C\ge C_0$, then for every $n\ge1$, $\varepsilon\in(0,1)$, $n$-qubit pure state $|\psi\rangle$, every family of query lists $P_{\ell,\varepsilon'}$ fixed before measuring, every level $\ell\in\{0,\dots,n-1\}$ and node $x\in\{0,1\}^\ell$ with $p_x>0$ and $\varepsilon_x<2$: with probability at least $1-2^{-cn}$ over the outcomes of the measurement list of Algorithm 1 (with the repaired grid $E$), the first if-condition of Algorithm 2 holds for $x$ at some $\varepsilon'\in E$ with $\varepsilon'\le0.01\varepsilon_x$.
--
--   Differences from the source:
--   - correction: $E=\{\varepsilon,2\varepsilon,4\varepsilon,\dots,1\}$ → $E=\{2^{-i}:0\le i\le\lceil\log_2(100\cdot2^n/\varepsilon)\rceil\}$ in Algorithms 1 and 2; reason: counterexample to the printed version: at the root $\varepsilon_\emptyset=\varepsilon<2$ and no $\varepsilon^\prime\in E$ is $\le0.01\varepsilon$, so the conclusion fails for every $|\psi\rangle$ (likewise every node with $p_x>2^{-\ell}/100$); the proof takes “the largest value in $E$ with $\varepsilon^\prime\le0.01\varepsilon_x$” and uses $\varepsilon^\prime/\varepsilon_x\ge0.005$, which needs $E$ to reach below $0.01\min_x\varepsilon_x\ge0.01\varepsilon2^{-n}$. Excluded: nothing; the copy count per query on the printed range is unchanged, and the added grid values below it receive $\lfloor C(\varepsilon^\prime/\varepsilon)2^{\ell}n^2\rfloor$ copies, i.e. none when that number is below 1
--   - reading: “at least 1 outcome labeled $(\ell,x,P,\cdot)$ … the first outcome if there are multiple” → at least as many outcomes labelled $(\ell,x,P,\cdot)$ as the multiplicity of $P$ in $P_{\ell,\varepsilon^\prime}$; the $r$-th outcome answers the $r$-th occurrence; reason: Find-Coeffs’ queries form a multiset (Theorem 15 queries each index $m_j$ times) and need independent answers
--   - generalization: $P_{\ell,\varepsilon^\prime}$ = the queries Find-Coeffs would use → any family of query lists (it may be drawn at random before measuring; the statement holds for each draw); reason: the proof only uses that there are at most $4^{n-\ell}$ distinct Pauli strings in each list
--   - reading: $1-2^{-\Omega(n)}$, “$C$ a large enough constant” → $\ge1-2^{-cn}$ for all $C\ge C_0$, with absolute $c,C_0$; reason: the paper’s asymptotic notation
--   - encoding: $C(\varepsilon^\prime/\varepsilon)2^{\ell}n^2$ copies; the pair $(\ell,P)$ → $\lfloor C(\varepsilon^\prime/\varepsilon)2^{\ell}n^2\rfloor$ copies; measured in the basis $Z^{\otimes\ell}\otimes P$ ($I$ measured in $Z$), prefix = first $\ell$ outcome bits, $P$-outcome = parity on the support of $P$; reason: copy counts are integers (on the printed range $\varepsilon^\prime\ge\varepsilon$ the count is $\ge Cn^2$, so rounding is immaterial; the floor gives the grid values below that range no copies, so the repaired grid adds no measurements); this realizes the pair by one Pauli product-basis measurement
--   - encoding: node $x$ with $\varepsilon_x<2$ → additionally $p_x>0$; $\varepsilon\in(0,1)$, $n\ge1$; reason: $\varepsilon_x$ is defined only for $p_x>0$ (it is $+\infty$ otherwise and then $\varepsilon_x<2$ fails)
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 11, p. 13

import Mathlib
import Definitions.hex_6b.hex_d6.Def_PauliPureTomo_estimate

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Lemma 11 (sufficient samples for a node), arXiv:2601.04444v2, p. 13, for Algorithm 1 with the
repaired grid `E` and any query family `Q` (`P_{ℓ,ε′} = Q (n−ℓ) ε′`): for a node `x` at level
`ℓ = n − k` with `ε_x < 2`, with probability `≥ 1 − 2^{−cn}` over the outcomes, the if-condition
of Algorithm 2 holds for `x` at some `ε′ ∈ E` with `ε′ ≤ 0.01 ε_x`. -/
theorem lemma_11 :
    ∃ C₀ c : ℝ, 0 < c ∧ ∀ C : ℝ, C₀ ≤ C → ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ ψ : Vec n, IsUnitVec ψ → ∀ Q : QueryFamily,
        ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ x : Fin (n - k) → Bool,
          0 < prefixWeight ψ x → epsNode ε ψ x < 2 →
            1 - (2 : ℝ) ^ (-(c * n)) ≤ recordProb ψ (buildMeasurementSet Q C n ε) (fun o =>
              ∃ ε' ∈ epsGrid n ε, ε' ≤ 0.01 * epsNode ε ψ x ∧
                Ready (buildMeasurementSet Q C n ε) o Q k x ε') := by sorry

end PauliPureTomo
