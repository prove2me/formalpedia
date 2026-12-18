-- Prove2me | Theorems.hex_fe.hex_79.Thm_SharpQMix_theorem_2_ii
-- name    : SharpQMix.theorem_2_ii
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:17.761304+00:00
-- url     : https://prove2.me/theorems/fe7991e9-e5e0-5989-a702-fd237b8034fc
-- title:
--   Theorem 2 (ii) — general ensembles: $|\Lambda|\le\sum_ih_2(p_i)\le\min\{h+1,2h\}$, prefactor $2$ optimal
-- statement:
--   In finite dimension, let $\{(p_i,\rho_i)\}_{i=1}^n$ be an ensemble (a probability vector $p$ and density matrices $\rho_i$) whose constituents evolve under Hamiltonians $H_i$ with $\|H_i\|\le1$, $\bar\rho(t)=\sum_ip_i\,e^{itH_i}\rho_ie^{-itH_i}$, and $\Lambda=\frac{d}{dt}S(\bar\rho(t))|_{t=0}$. Then the rate exists and
--
--   $$
--   |\Lambda|\le\sum_{i=1}^nh_2(p_i)\le\min\{h(\{p_i\})+1,\,2h(\{p_i\})\},
--   $$
--
--   where $h(\{p_i\})=-\sum_ip_i\log p_i$ is the Shannon entropy (natural logarithm). Moreover the universal prefactor $2$ of $h$ is optimal: for every $c<2$ some such ensemble and Hamiltonians have $|\Lambda|>c\,h(\{p_i\})$.
--
--   This corrects the Lieb–Vershynina conjecture for general ensembles by a factor of $2$.
--
--   Differences from the source:
--   - encoding: rate $\frac{d}{dt}S(\bar\rho(t))|_{t=0}$ → existence of $\Lambda$ with `HasDerivAt` of $t\mapsto S(\bar\rho(t))$ at $0$, stated in the conclusion; reason: the rate is the derivative; asserting it exists avoids the junk value of `deriv` at a non-differentiable point
--   - encoding: $S(\rho)=-\operatorname{Tr}\rho\log\rho$ → the published `FuchsThesis.Holevo.vnEntropy`, $-\sum_j\lambda_j\ln\lambda_j$ over the eigenvalues; reason: the same function on Hermitian matrices, natural logarithm and $0\log0=0$
--   - encoding: $\|H\|$ → operator norm of $H$ on $\mathbb C^n$ with the Euclidean norm; reason: the paper's operator norm (p. 1)
--   - encoding: ensemble index $i=1,\dots,n$ → index `Fin k`; reason: same finite index set
--   - reading: 'the universal prefactor 2 of $h$ is optimal' → for every $c<2$ there are a dimension $m$, an ensemble indexed by `Fin k` and Hermitian $H_i$ with $\|H_i\|\le1$ such that $c\,h(\{p_i\})<|\Lambda|$; reason: optimality of the prefactor means no bound $|\Lambda|\le c\,h$ with $c<2$ holds for all ensembles (the proof's witnesses come from family (17))
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Theorem 2 (ii), p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_7a.hex_50.Def_SharpQMix_Rates
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy

open Matrix
open scoped ComplexOrder

namespace SharpQMix

/-- **Theorem 2 (ii)** (arXiv:2609.39814v1, Eq. (22), p. 3). In finite dimension, for every ensemble
`{(pᵢ, ρᵢ)}_{i=1}^k` whose constituents evolve under Hamiltonians with `‖Hᵢ‖ ≤ 1`, the mixing rate
`Λ = d/dt S(ρ̄(t))|_{t=0}`, `ρ̄(t) = ∑ᵢ pᵢ e^{itHᵢ} ρᵢ e^{−itHᵢ}`, exists and
`|Λ| ≤ ∑ᵢ h₂(pᵢ) ≤ min{h({pᵢ}) + 1, 2 h({pᵢ})}`, with `h` the Shannon entropy; moreover the
prefactor `2` of `h` is optimal: no bound `|Λ| ≤ c h({pᵢ})` with `c < 2` holds for all such
ensembles. -/
theorem theorem_2_ii :
    (∀ {n : Type} [Fintype n] [DecidableEq n] (k : ℕ) (p : Fin k → ℝ) (ρ Hm : Fin k → Matrix n n ℂ),
      (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, IsDensity (ρ i)) →
      (∀ i, (Hm i).IsHermitian) → (∀ i, opNorm (Hm i) ≤ 1) →
      ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (ensembleMix p ρ Hm t)) Λ 0 ∧
        |Λ| ≤ ∑ i, Real.binEntropy (p i) ∧
        ∑ i, Real.binEntropy (p i) ≤ min (shannon p + 1) (2 * shannon p)) ∧
    (∀ c : ℝ, c < 2 →
      ∃ (m k : ℕ) (p : Fin k → ℝ) (ρ Hm : Fin k → Matrix (Fin m) (Fin m) ℂ),
        (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensity (ρ i)) ∧
        (∀ i, (Hm i).IsHermitian) ∧ (∀ i, opNorm (Hm i) ≤ 1) ∧
        ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (ensembleMix p ρ Hm t)) Λ 0 ∧
          c * shannon p < |Λ|) := by sorry

end SharpQMix
