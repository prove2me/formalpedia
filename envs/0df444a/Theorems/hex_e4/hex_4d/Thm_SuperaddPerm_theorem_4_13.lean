-- Prove2me | Theorems.hex_e4.hex_4d.Thm_SuperaddPerm_theorem_4_13
-- name    : SuperaddPerm.theorem_4_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:10.418733+00:00
-- url     : https://prove2.me/theorems/e44d148d-045d-5016-b3bb-bf6e668b6822
-- title:
--   Theorem 4.13 — $57\,836\,025$ permutations of $[N_{\rm NA}]$ with $H_{\min}(\Phi\otimes\bar\Phi)<2H_{\min}(\Phi)$; dimensions $195$, $58\,429\,215(N_{\rm NA}-1)$, $1\,460\,730\,375(N_{\rm NA}-1)$
-- statement:
--   For $k=195$, $m=39$, $q=5$ ($t=5/39$), $\ell=197$ and the phase family (185), there exists a tuple $\sigma_{N_{\rm NA}}\in S^{57\,836\,025}_{N_{\rm NA}}$ (198) — indexed by $\Theta=\mathbb Z_{195}^2\times\mathbb Z_{39}^2$, $|\Theta|=57\,836\,025$ — for which
--
--   $$H_{\min}(\Phi^\sigma_{N_{\rm NA}}\otimes\bar\Phi^\sigma_{N_{\rm NA}})<2H_{\min}(\Phi^\sigma_{N_{\rm NA}}).\qquad(199)$$
--
--   The corresponding dimensions are $\dim(\text{output})=195$, $\dim(\text{environment})=58\,429\,215\,(N_{\rm NA}-1)$ and $\dim(\text{input})=\operatorname{rank}P^\sigma_{N_{\rm NA}}=1\,460\,730\,375\,(N_{\rm NA}-1)$ (200), for every tuple.
--
--   Differences from the source:
--   - encoding: S^{57 836 025}_{N_NA}; dim(output), dim(environment), dim(input) → Θ → S_{N_NA} with Fintype.card Θ = 57836025; card (Fin 195); rank of the projection onto E_N = ℂ^195 ⊗ ℂ^{39²} ⊗ K_N ⊗ ℂ^197; rank of P^σ_N; reason: the dimensions of the concrete output, environment and input spaces of the construction
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
--   - encoding: log (natural, Section 4.4 numerics) → Real.log / Real.negMulLog; reason: the paper's numerics (H_Bell = 9.5767, 8(1 + log s) < 151) are in nats; same values
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Theorem 4.13, p. 29

import Definitions.hex_8f.hex_d9.Def_SuperaddPerm_Numerics

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Theorem 4.13 (Finite-dimensional consequence of the numerical bounds), arXiv:2608.25961v2,
p. 29. For `k = 195`, `m = 39`, `q = 5` (`t = 5/39`), `ℓ = 197` and the phase family (185), there is
a tuple `σ_{N_NA} ∈ S_{N_NA}^{57 836 025}` (198) (`|Θ| = 195² · 39² = 57 836 025`) with
`Hmin(Φ^σ_{N_NA} ⊗ Φ̄^σ_{N_NA}) < 2 Hmin(Φ^σ_{N_NA})` (199). The corresponding dimensions are
`dim(output) = 195`, `dim(environment) = 58 429 215 (N_NA − 1)` and
`dim(input) = rank P^σ_{N_NA} = 1 460 730 375 (N_NA − 1)` (200). -/
theorem theorem_4_13 :
    Fintype.card (Theta 195 39) = 57836025 ∧
    (∃ σ : Theta 195 39 → Equiv.Perm (Fin NNA), hminPairN 5 R185 σ < 2 * hminN 5 R185 σ) ∧
    ∀ σ : Theta 195 39 → Equiv.Perm (Fin NNA),
      Fintype.card (Fin 195) = 195 ∧
      (envProj 195 39 NNA 197).rank = 58429215 * (NNA - 1) ∧
      (Pmat 5 R185 σ).rank = 1460730375 * (NNA - 1) := by sorry

end SuperaddPerm
