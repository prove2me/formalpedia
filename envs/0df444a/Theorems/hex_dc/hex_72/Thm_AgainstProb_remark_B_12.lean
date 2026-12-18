-- Prove2me | Theorems.hex_dc.hex_72.Thm_AgainstProb_remark_B_12
-- name    : AgainstProb.remark_B_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:38.19543+00:00
-- url     : https://prove2.me/theorems/dc72caee-962e-5c80-b57f-5198c41d2509
-- title:
--   Remark B.12 — measurements with separable effects, and every subset of them (e.g. LOCC), give non-robust representations
-- statement:
--   Let $H_A,H_B$ be separable infinite-dimensional Hilbert spaces and $\mathcal M_{\mathrm{sep}}$ the set of measurements on $H_A\otimes H_B$ all of whose effects are separable. Then $P_{\mathcal M_{\mathrm{sep}}}$ is not robust, and $P_{\mathcal M'}$ is not robust for every $\mathcal M'\subseteq\mathcal M_{\mathrm{sep}}$ (for example the LOCC measurements).
--
--   Differences from the source:
--   - reading: "effects are separable" on an infinite-dimensional H_A ⊗ H_B (not defined in the paper) → E is in the weak-operator closure of the cone of finite sums Σ_m P_m ⊗ Q_m with P_m, Q_m ≥ 0 (IsSeparableOp); reason: the largest of the usual closures (it contains the norm and strong closures), so the statement implies theirs; it contains the effects of M⊗, so Corollary 7 is a special case
--   - encoding: separable infinite-dimensional H_A, H_B and the Hilbert tensor product H_A ⊗ H_B → H_A = H_B = ℓ²(ℕ), H_A ⊗ H_B = ℓ²(ℕ × ℕ) with e_i ⊗ e_j ↦ e_(i,j); A ⊗ B characterized by its matrix elements; reason: every such H_X is unitarily equivalent to ℓ²(ℕ) and robustness, fragility and d_M are invariant under unitary equivalence
--   - encoding: trace class, the trace norm ‖·‖₁ and the trace tr on a separable Hilbert space → published IsModulusTraceClass, modulusTraceNorm and basisOperatorTrace (scalar field ℂ, a chosen Hilbert basis); tr(·) is the real part of the basis trace; D(H) is the published HayashiHoeffding.IsDensityOp; reason: the basis trace and trace norm are basis independent on trace-class operators and the traces used are real; same instances
--   - encoding: a measurement is a POVM on a measurable space (Ω, Σ_M), continuous outcomes allowed → structure POVM with Ω : Type, M(F) = 0 off Σ_M, M(F) ≥ 0, M(Ω) = 1, and for every x the set function F ↦ ⟨x, M(F)x⟩ is a measure on Σ_M; reason: by polarization this is weak countable additivity; values off Σ_M are never used; every outcome space of the paper is a type of the first universe
--   - encoding: real suprema and infima (‖·‖_M, d_M, δ, distances to sets, ‖P_M(·)‖₁ as a supremum over finite measurable partitions) → ℝ≥0∞-valued suprema/infima; the total-variation norm as a supremum over finite disjoint measurable families; reason: the values are finite wherever the paper uses them; the supremum over disjoint families equals that over partitions; inf over ∅ is ⊤ (no junk 0)
-- source:
--   arXiv:2601.18872v2, Remark B.12, p. 30

import Mathlib
import Definitions.hex_14.hex_93.Def_AgainstProb_Bipartite

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Remark B.12 (arXiv:2601.18872v2, p. 30): the set `M_sep` of measurements on `H_A ⊗ H_B` whose
effects are separable does not give a robust representation, and neither does any subset of
`M_sep` (e.g. the LOCC measurements). -/
theorem remark_B_12 :
    ¬ Robust sepPOVMs ∧ ∀ M' : Set (POVM L2NN), M' ⊆ sepPOVMs → ¬ Robust M' := by sorry

end AgainstProb
