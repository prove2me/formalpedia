-- Prove2me | Theorems.hex_e8.hex_a2.Thm_SmoothEntropyHT_lemma_8
-- name    : SmoothEntropyHT.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:51.338743+00:00
-- url     : https://prove2.me/theorems/e8a2fb24-0ee0-57f6-b46c-db11cca998f1
-- title:
--   Lemma 8 — $\lim_{\varepsilon\to0}\limsup_n\frac1n\min_{\omega_n}D^\varepsilon_{\max}(\rho_{AB}^{\otimes n}\|\sigma_A^{\otimes n}\otimes\omega_n)=D(\rho_{AB}\|\sigma_A\otimes\rho_B)$
-- statement:
--   Let $\rho_{AB}$ be a bipartite state and $\sigma_A$ a state with $\operatorname{supp}\rho_A\subseteq\operatorname{supp}\sigma_A$. Then
--   $$\lim_{\varepsilon\to0}\limsup_{n\to\infty}\frac1n\min_{\omega_n\in D(H_B^{\otimes n})}D^\varepsilon_{\max}(\rho_{AB}^{\otimes n}\|\sigma_A^{\otimes n}\otimes\omega_n)=D(\rho_{AB}\|\sigma_A\otimes\rho_B);$$
--   the limit as $\varepsilon\searrow0$ exists and has this value.
--
--   Differences from the source:
--   - reading: lim as eps -> 0 → limit along eps -> 0 from above (nhdsWithin 0 (Ioi 0)); reason: D^eps_max is defined for 0 <= eps <= 1 (Definition 2)
--   - encoding: min in Lemma 8 (min over omega_n) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: sigma_A^{⊗n} ⊗ omega_n on (H_A ⊗ H_B)^{⊗n} → regroup n (σA^{⊗n} ⊗ₖ ω), the canonical reindexing (H_A^{⊗n} ⊗ H_B^{⊗n} ≅ (H_A ⊗ H_B)^{⊗n}); reason: the paper uses this identification implicitly
--   - encoding: (1/n) for n in N = {1, 2, ...} → (n : ℝ)⁻¹ for every n, the n = 0 term being 0; reason: a limsup does not depend on finitely many terms
--   - encoding: supp rho subset of supp sigma → SuppLE rho sigma: ker sigma inside ker rho; reason: for positive semidefinite operators the two conditions are equivalent
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: the divergences and the limsup with values in [-inf, +inf] (log 0 = -inf, +inf off support) → the divergences and the limsup valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Lemma 8, p. 6

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Lemma 8, p. 6: for a bipartite state `ρ_{AB}` and a state `σ_A` with
`supp ρ_A ⊆ supp σ_A`,
`lim_{ε → 0} limsup_{n → ∞} (1/n) min_{ω_n ∈ D(H_B^{⊗n})} D^ε_max(ρ_{AB}^{⊗n} ‖ σ_A^{⊗n} ⊗ ω_n)
  = D(ρ_{AB} ‖ σ_A ⊗ ρ_B)`
(the limit `ε ↘ 0` exists and has this value; the minimum is written as an infimum). -/
theorem lemma_8 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρAB : Matrix (a × b) (a × b) ℂ) (hρ : IsDensity ρAB)
    (σA : Matrix a a ℂ) (hσ : IsDensity σA) (hsupp : SuppLE (ptraceB ρAB) σA) :
    Tendsto (fun ε : ℝ => limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ⨅ (ω : Matrix (Fin n → b) (Fin n → b) ℂ) (_ : IsDensity ω),
          Dsmooth ε (tensorPow n ρAB) (regroup n (tensorPow n σA ⊗ₖ ω))) atTop)
      (𝓝[>] 0) (𝓝 (relEnt ρAB (σA ⊗ₖ ptraceA ρAB))) := by sorry

end SmoothEntropyHT
