-- Prove2me | Theorems.hex_ec.hex_b5.Thm_FBConverseQC_corollary_23
-- name    : FBConverseQC.corollary_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:54.405113+00:00
-- url     : https://prove2.me/theorems/ecb56f13-d76b-51fd-9c87-0b8e34dabf4b
-- title:
--   Corollary 23 (corrected: under Theorem 22's instrument closure): $\beta^\Omega_\epsilon(\mathcal E,\rho_A)$ is jointly convex in $\epsilon$ and $\rho_A$
-- statement:
--   For a channel $\mathcal E$ and a class $\Omega$ as in Theorem 22 (containing $\mathbf{LC1}$, with instrument-closed test set), $(\epsilon,\rho_A)\mapsto\beta^\Omega_\epsilon(\mathcal E,\rho_A)=\sup_{\sigma_B}\beta^\Omega_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\sigma_B)$ is finite and jointly convex on $[0,1]\times\mathrm{states}(A)$.
--
--   Differences from the source:
--   - correction: Corollary 23 under Theorem 22’s hypothesis (Ω contains LC1) → Ω contains LC1 and InstrumentClosed Ω; reason: inherited from the correction of Theorem 22, whose instances (E(1) the replacement channel X ↦ Tr(X)σ_B) the corollary maximises over; excluded: classes containing LC1 whose test sets are not instrument-closed
--   - encoding: convexity of the [0, +∞]-valued function → finiteness plus ConvexOn of toReal; reason: the first clause makes toReal the value
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Corollary 23, p. 9

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Corollary 23, p. 9: under the hypotheses of Theorem 22 (`Ω` contains `LC1`
and, as corrected there, is closed under Alice-side instrument preprocessing of tests),
`(ϵ, ρ_A) ↦ β^Ω_ϵ(E, ρ_A) = max_{σ_B} β^Ω_ϵ(E ρ_{ÃA} ‖ ρ_Ã σ_B)` is jointly convex on
`[0,1] × states(A)`; it is finite there (first clause). -/
theorem corollary_23 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b] (E : QMap a b) (hE : IsCPTP E)
    (Ω : OpClass) (hLC1 : ClassContains Ω classLC1) (hInstr : InstrumentClosed Ω) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ {ρ : Matrix a a ℂ | IsState ρ}, betaChan Ω p.1 E p.2 ≠ ⊤) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ {ρ : Matrix a a ℂ | IsState ρ})
        (fun p => (betaChan Ω p.1 E p.2).toReal) := by sorry

end FBConverseQC
