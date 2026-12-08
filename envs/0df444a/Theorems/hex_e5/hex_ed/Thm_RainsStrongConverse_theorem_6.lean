-- Prove2me | Theorems.hex_e5.hex_ed.Thm_RainsStrongConverse_theorem_6
-- name    : RainsStrongConverse.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:13.942556+00:00
-- url     : https://prove2.me/theorems/e5edf19c-d909-517e-ba2f-3e50aa9b9256
-- title:
--   Theorem 6 — weak subadditivity $\widetilde R_\alpha(\mathcal N^{\otimes n})\le n\widetilde R_\alpha(\mathcal N)+\frac{\alpha|A|^2}{\alpha-1}\log n$
-- statement:
--   Let $\mathcal N_{A\to B}$ be a quantum channel. For all $\alpha>1$ and $n\in\mathbb N=\{1,2,\dots\}$,
--   $$\widetilde R_\alpha(\mathcal N^{\otimes n})\ \le\ n\,\widetilde R_\alpha(\mathcal N)+\frac{\alpha|A|^2}{\alpha-1}\log n,$$
--   where $|A|$ is the dimension of the single-copy input and $\mathcal N^{\otimes n}$ acts on $A^n$.
--
--   Differences from the source:
--   - encoding: n ∈ ℕ (ℕ = {1, 2, …}) → n : ℕ with 1 ≤ n; reason: the paper indexes from 1 (log n); same instances
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Theorem 6, p. 7

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Theorem 6 (p. 7), weak subadditivity of the Rényi Rains information: for
every channel `N_{A→B}`, all `α > 1` and `n ∈ ℕ = {1, 2, …}`,
`R̃_α(N^{⊗n}) ≤ n R̃_α(N) + (α |A|² / (α − 1)) log n` (60). -/
theorem theorem_6 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (N : QMap a b) (hN : IsCPTP N) (α : ℝ) (hα : 1 < α) (n : ℕ)
    (hn : 1 ≤ n) :
    renyiRainsInfo α (tensorPow N n) ≤
      ((n : ℝ) : EReal) * renyiRainsInfo α N +
        (((α * (Fintype.card a : ℝ) ^ 2 / (α - 1)) * Real.logb 2 n : ℝ) : EReal) := by sorry

end RainsStrongConverse
