-- Prove2me | Theorems.hex_ea.hex_ec.Thm_GenEntropies_sdp_duality
-- name    : GenEntropies.sdp_duality
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:57.347763+00:00
-- url     : https://prove2.me/theorems/eaec2442-ff38-54df-a06d-3ae40946530a
-- title:
--   SDP for $D^\epsilon_H$: primal value = dual value; primal attained for $\epsilon\le\mathrm{Tr}\rho$, dual attained for $\epsilon<\mathrm{Tr}\rho$ (corrected: dual attainment)
-- statement:
--   Let $\rho\in\mathcal S_\le(\mathcal H)$, $\sigma\succeq0$ and $0<\varepsilon\le1$. Then
--   $$2^{-D^\varepsilon_H(\rho\|\sigma)}=\tfrac1\varepsilon\inf\{\operatorname{Tr}Q\sigma:0\le Q\le1,\ \operatorname{Tr}Q\rho\ge\varepsilon\}=\sup\{\mu-\operatorname{Tr}X/\varepsilon:\ \mu\ge0,\ X\succeq0,\ \mu\rho\le\sigma+X\}$$
--   (both sides in $[0,\infty]$). If $\varepsilon\le\operatorname{Tr}\rho$ the primal infimum is attained, and if $\varepsilon<\operatorname{Tr}\rho$ the dual supremum is attained.
--
--   Differences from the source:
--   - correction: the dual program is a maximization with dual-optimal solutions for every ε ∈ (0, 1] → the dual supremum is attained when ε < Tr ρ; the primal minimum is attained when ε ≤ Tr ρ; the values agree for every ε ∈ (0, 1]; reason: at ε = Tr ρ the dual supremum need not be attained: ρ = |+⟩⟨+|, σ = |0⟩⟨0|, ε = 1 give primal value 1/2 and dual value (μ + 1 − √(μ² + 1))/2 < 1/2 at every μ; strict primal feasibility (Theorem 2.2, p. 6) holds exactly when ε < Tr ρ
--   - encoding: min / max of the two programs → value equality in [0, ∞] (betaEps ε ρ σ / ε = ⨆ of ofReal(μ − Tr X/ε) over dual-feasible pairs) plus separate attainment clauses (IsPrimalOpt, IsDualOpt); reason: an infeasible primal has value ∞ (footnote 3, p. 5) and the dual is then unbounded; the dual value at μ = 0, X = 0 is 0, so truncating dual values at 0 changes no supremum
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, SDP for D_H, Section 3.3.1 (p. 8)

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- SDP for `D^ε_H`, arXiv:1211.3141v2, Section 3.3.1, p. 8. For `ρ ∈ S≤(H)`, `σ ≥ 0` and
`0 < ε ≤ 1`: (i) the primal value `2^{−D^ε_H(ρ‖σ)} = (1/ε) inf{Tr Qσ : 0 ≤ Q ≤ 1, Tr Qρ ≥ ε}`
(in `[0, ∞]`) equals the dual value `sup{μ − Tr X / ε : μ ≥ 0, X ≥ 0, μρ ≤ σ + X}`;
(ii) if `ε ≤ Tr ρ` the primal minimum is attained; (iii) if `ε < Tr ρ` the dual maximum is
attained. -/
theorem sdp_duality {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsSubState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    betaEps ε ρ σ / ENNReal.ofReal ε =
        (⨆ (μ : ℝ) (X : Matrix d d ℂ) (_ : IsDualFeasible ρ σ μ X),
          ENNReal.ofReal (μ - X.trace.re / ε)) ∧
      (ε ≤ ρ.trace.re → ∃ Q : Matrix d d ℂ, IsPrimalOpt ε ρ σ Q) ∧
      (ε < ρ.trace.re → ∃ (μ : ℝ) (X : Matrix d d ℂ), IsDualOpt ε ρ σ μ X) := by sorry

end GenEntropies
