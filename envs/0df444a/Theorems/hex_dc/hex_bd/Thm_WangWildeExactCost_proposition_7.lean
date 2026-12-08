-- Prove2me | Theorems.hex_dc.hex_bd.Thm_WangWildeExactCost_proposition_7
-- name    : WangWildeExactCost.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:00.176374+00:00
-- url     : https://prove2.me/theorems/dcbd13ee-c13d-58b5-9525-d3b6e2d55dd8
-- title:
--   Proposition 7 — $E_\kappa(N)=\sup_{\rho_{RA}}E_\kappa(N(\rho_{RA}))$
-- statement:
--   Let $N_{A\to B}$ be a quantum channel. Then
--   $$E_\kappa(N_{A\to B})=\sup_{\rho_{RA}}E_\kappa(N_{A\to B}(\rho_{RA})),$$
--   where the supremum is over all states $\rho_{RA}$ with the system $R$ arbitrary (a separable reference system held by Alice; the cut of $N(\rho_{RA})$ is $R|B$).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - encoding: R arbitrary → R any countable index type (a separable Hilbert space); reason: standing convention; same instances
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 7, p. 7

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 7** (arXiv:1809.09592v2, p. 7, Eq. (46)). For every channel `N_{A→B}`,
`E_κ(N) = sup_{ρ_{RA}} E_κ(N(ρ_{RA}))`, over all states `ρ_{RA}` with `R` arbitrary (separable). -/
theorem proposition_7 {A B : Type} [Countable A] [Countable B] (N : Op A → Op B) (hN : IsTraceClassChannel N) :
    kappaChannel N =
      ⨆ (R : Type) (_ : Countable R) (ρ : Op (R × A)) (_ : IsDensity ρ),
        kappaState (ampL N ρ) := by sorry

end WangWildeExactCost
