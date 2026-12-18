-- Prove2me | Theorems.hex_e2.hex_eb.Thm_AgainstProb_lemma_B_10
-- name    : AgainstProb.lemma_B_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:32.208068+00:00
-- url     : https://prove2.me/theorems/e2eb8cc8-f26f-54e5-8f77-e59e3c9631ee
-- title:
--   Lemma B.10 — the set of all measurements has asymptotic entropy at most 2^{2^{n+log n+3}}
-- statement:
--   Let $H$ be a separable infinite-dimensional complex Hilbert space and $\mathcal M_{\mathrm{all}}$ the set of all measurements on $H$. Then $P_{\mathcal M_{\mathrm{all}}}$ has asymptotic entropy at most $(2^{2^{n+\log n+3}})_{n\in\mathbb N}$, $\log=\log_2$.
--
--   Differences from the source:
--   - reading: a separable Hilbert space H → a separable H with ¬ FiniteDimensional ℂ H; reason: Definition 5 needs projectors of rank ≥ 2^n for every n, and the proof uses a basis indexed by ℕ; on finite-dimensional H no such family exists
--   - encoding: log(n), including n = 0 → Real.logb 2 n, which is 0 at n = 0; reason: log is the binary logarithm ((B.51)); at n = 0 the bound is 2^{2^3}, and a single term does not affect Definition 5 (ε_0 is unconstrained)
--   - encoding: M_all, the set of all measurements → Set.univ : Set (POVM H); reason: all POVMs with outcome spaces in Type
--   - encoding: nested projectors Π_{2^n} with rank(Π_{2^n}) ≥ 2^n → P n: orthogonal projections (IsStarProjection) with increasing ranges, finite rank and finrank ≥ 2^n; reason: notation (index 2^n written n); the restriction M|Π of p. 6 is defined for orthogonal finite-rank projectors
--   - encoding: trace class, the trace norm ‖·‖₁ and the trace tr on a separable Hilbert space → published IsModulusTraceClass, modulusTraceNorm and basisOperatorTrace (scalar field ℂ, a chosen Hilbert basis); tr(·) is the real part of the basis trace; D(H) is the published HayashiHoeffding.IsDensityOp; reason: the basis trace and trace norm are basis independent on trace-class operators and the traces used are real; same instances
--   - encoding: a measurement is a POVM on a measurable space (Ω, Σ_M), continuous outcomes allowed → structure POVM with Ω : Type, M(F) = 0 off Σ_M, M(F) ≥ 0, M(Ω) = 1, and for every x the set function F ↦ ⟨x, M(F)x⟩ is a measure on Σ_M; reason: by polarization this is weak countable additivity; values off Σ_M are never used; every outcome space of the paper is a type of the first universe
--   - encoding: real suprema and infima (‖·‖_M, d_M, δ, distances to sets, ‖P_M(·)‖₁ as a supremum over finite measurable partitions) → ℝ≥0∞-valued suprema/infima; the total-variation norm as a supremum over finite disjoint measurable families; reason: the values are finite wherever the paper uses them; the supremum over disjoint families equals that over partitions; inf over ∅ is ⊤ (no junk 0)
-- source:
--   arXiv:2601.18872v2, Lemma B.10, p. 28

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Lemma B.10 (arXiv:2601.18872v2, p. 28): on an infinite-dimensional separable `H`, the set
`M_all` of all measurements has asymptotic entropy at most `(2^{2^{n + log n + 3}})_n`
(`log = log₂`). -/
theorem lemma_B_10 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    AsymptoticEntropyAtMost (Set.univ : Set (POVM H))
      (fun n => (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) + Real.logb 2 n + 3))) := by sorry

end AgainstProb
