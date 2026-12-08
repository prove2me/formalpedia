-- Prove2me | Theorems.hex_ea.hex_f1.Thm_RainsStrongConverse_proposition_2
-- name    : RainsStrongConverse.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:15.679775+00:00
-- url     : https://prove2.me/theorems/eaf15964-85ab-5ffe-9b96-d4f23835dcc0
-- title:
--   Proposition 2 — for a covariant channel, purifying the group-averaged input does not decrease $R_{\mathbf D}$
-- statement:
--   Let $\mathbf D$ be a generalized divergence and $\mathcal N_{A\to B}$ a channel covariant with respect to unitary representations $U_A$, $V_B$ of a finite group $G$ (25). Let $\rho_A$ be a state, $\phi^\rho_{RA}$ a purification of $\rho_A$ and $\rho_{RB}=(\mathrm{id}_R\otimes\mathcal N)(\phi^\rho_{RA})$. Let $\bar\rho_A=\frac1{|G|}\sum_gU_A(g)\rho_AU_A(g)^\dagger$ be the group average (26), $\phi^{\bar\rho}_{R'A}$ a purification of $\bar\rho_A$ and $\bar\rho_{R'B}=(\mathrm{id}_{R'}\otimes\mathcal N)(\phi^{\bar\rho}_{R'A})$. Then
--   $$R_{\mathbf D}(R'{:}B)_{\bar\rho}\ \ge\ R_{\mathbf D}(R{:}B)_\rho .$$
--
--   Differences from the source:
--   - generalization: a generalized divergence D : S × P → ℝ → an EReal-valued family D over all finite systems, monotone under every CPTP map between finite systems; reason: the paper applies the notion to D̃α and D, which take +∞; every real-valued generalized divergence is an EReal-valued one, so the Lean statement specializes to the printed one
--   - generalization: both purifications on the same reference system R → purifications on arbitrary finite reference systems R and R′; reason: the proof relates purifications by an isometry on the purifying system (p. 5), under which R_D is invariant; R′ = R is the printed case
--   - encoding: ρ_A ∈ S(A) as a separate hypothesis → omitted: ρ_A = tr_R φ^ρ_RA for a pure φ^ρ_RA is automatically a state; reason: redundant hypothesis; same instances
--   - encoding: unitary representations g ↦ U_A(g), g ↦ V_B(g) → monoid homomorphisms G →* U(A), G →* U(B); reason: Lean convention; same instances
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Proposition 2, p. 5

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Proposition 2 (p. 5): let `N_{A→B}` be a channel covariant for unitary
representations `U_A`, `V_B` of a finite group `G`, `ρ_A` a state (given through its purification), `φ^ρ_{RA}` a purification of
`ρ_A` and `φ^ρ̄_{R′A}` a purification of the group average `ρ̄_A = (1/|G|) Σ_g U_A(g) ρ_A U_A(g)†`.
Then `R_D(R:B)_ρ ≤ R_D(R′:B)_ρ̄` for every generalized divergence `D`, where
`ρ_{RB} = (id_R ⊗ N)(φ^ρ)` and `ρ̄_{R′B} = (id_{R′} ⊗ N)(φ^ρ̄)`. -/
theorem proposition_2 (D : Divergence) (hD : IsGeneralizedDivergence D) {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {G : Type} [Group G] [Fintype G] (U : G →* Matrix.unitaryGroup a ℂ)
    (V : G →* Matrix.unitaryGroup b ℂ) (N : QMap a b) (hN : IsCPTP N)
    (hcov : IsCovariant U V N) (ρ : Matrix a a ℂ)
    {r r' : Type} [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
    (φ : Matrix (r × a) (r × a) ℂ) (hφ : IsPure φ) (hφρ : ptraceLeft r a φ = ρ)
    (φ' : Matrix (r' × a) (r' × a) ℂ) (hφ' : IsPure φ')
    (hφ'ρ : ptraceLeft r' a φ' = groupAverage U ρ) :
    rainsRelEnt D (idTensor r N φ) ≤ rainsRelEnt D (idTensor r' N φ') := by sorry

end RainsStrongConverse
