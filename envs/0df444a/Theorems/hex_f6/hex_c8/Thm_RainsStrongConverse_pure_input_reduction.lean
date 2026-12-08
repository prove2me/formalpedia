-- Prove2me | Theorems.hex_f6.hex_c8.Thm_RainsStrongConverse_pure_input_reduction
-- name    : RainsStrongConverse.pure_input_reduction
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:15.359832+00:00
-- url     : https://prove2.me/theorems/f6c87226-7d9a-5917-a9dd-edcc26500e0f
-- title:
--   Pure-input reduction — for $\alpha>1$ the supremum in $\widetilde R_\alpha(\mathcal N)$ is attained over pure inputs with a reference of dimension $|A|$
-- statement:
--   Let $\alpha>1$ and $\mathcal N_{A\to B}$ a channel. The maximization in $\widetilde R_\alpha(\mathcal N)$ may be performed over pure bipartite states $\rho_{RA}$ with a reference system $R$ of dimension $|A|$:
--   $$\widetilde R_\alpha(\mathcal N)=\sup_{\phi_{A'A}\ \text{pure}}\widetilde R_\alpha(A'{:}B)_{(\mathrm{id}_{A'}\otimes\mathcal N)(\phi_{A'A})},$$
--   where $A'$ is a copy of $A$.
--
--   Differences from the source:
--   - reading: "it suffices to perform the maximization over pure states … the dimension of R no larger than that of A" → the equality of R̃α(N) with the supremum over pure states on A′A, A′ a copy of A; reason: both sentences say exactly this; a pure state with a smaller reference embeds isometrically into A′ (Schmidt decomposition), so "no larger than |A|" and "equal to |A|" give the same supremum
--   - encoding: sup over reference systems R and states ρ_RA → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no divergence value; same instances
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Pure-input reduction (Section III-C, p. 6), p. 6

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, pure-input reduction (Section III-C, p. 6): for `α > 1` the supremum
defining `R̃_α(N)` may be restricted to pure inputs `φ_{RA}` with a reference system `R ≅ A` of
dimension `|A|`: `R̃_α(N) = sup_{φ pure on A′A} R̃_α(A′:B)_{(id_{A′} ⊗ N)(φ)}`. -/
theorem pure_input_reduction {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (α : ℝ) (hα : 1 < α) (N : QMap a b) (hN : IsCPTP N) :
    renyiRainsInfo α N =
      ⨆ (φ : Matrix (a × a) (a × a) ℂ) (_ : IsPure φ), renyiRains α (idTensor a N φ) := by sorry

end RainsStrongConverse
