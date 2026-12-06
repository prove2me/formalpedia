-- Prove2me | Theorems.hex_e2.hex_40.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_nodeSum
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_nodeSum
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T23:11:32.852923+00:00
-- url     : https://prove2.me/theorems/e24031e0-45f5-5fec-9578-05fbb14d9e31
-- title:
--   KEY-CONV sub-leaf CONV-NODESUM: the Laplace integral of the pushed-forward Post-Widder measure is the node sum
-- statement:
--   KEY-CONV sub-leaf CONV-NODESUM: the Laplace integral of the pushed-forward Post–Widder measure is the node sum. With $\gamma_{x,m}$ the finitely supported measure of KEY-SHIFT/KEY-PW (atoms at $k/m$ with masses $(w^x_m k).toNNReal$, where $w^x_m k = \binom{m}{k} \sum_{i=0}^{m-k} (-1)^i \binom{m-k}{i} f(x + k + i)$) and $\sigma'_{x,m}$ its pushforward under $u \mapsto -\log u$ restricted to $u > 0$ (the density-free form of KEY-PW R1), one has for every $\theta > 0$, under the hypothesis that all weights $w^x_m k$ are nonnegative,
--   $$\int_{[0,\infty)} e^{-\theta t} \, d\sigma'_{x,m}(t) = \sum_{k=0}^{m} w^x_m k \left(\frac{k}{m}\right)^{\theta}.$$
--   Indeed $\sigma'_{x,m}$ is supported on the points $-\log(k/m)$, $1 \leq k \leq m$ (the $k = 0$ atom sits at $u = 0$ and is removed by the restriction to $u > 0$; its contribution on the right is $w^x_m 0 \cdot 0^{\theta} = 0$ since $\theta > 0$), with masses $w^x_m k \geq 0$, and $e^{-\theta \cdot (-\log(k/m))} = (k/m)^{\theta}$. This is the plumbing identity that turns the conclusion of KEY-CONV into the explicit node-sum convergence of CONV-LAPCONV: under the R1 form of KEY-PW there are no $\sigma_0$-density boundary terms. The nonnegativity hypothesis is the output of the $hsumh$ sign machinery of KEY-SHIFT/KEY-PW (at general base point $x$); it is carried as a hypothesis here so that this leaf is pure measure plumbing (finite-support integral evaluation: `integral_fintype` / finite `Measure.sum` evaluation plus `Real.exp_log` at the nodes).
--
--   Formalization Note: $\gamma_{x,m}$ is written in the exact finite-sum form published in KEY-PW R1 (`Finset.range (m + 1)` sum of `.toNNReal • Measure.dirac` terms), and the weight is written out in full.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY-CONV sub-leaf CONV-NODESUM, 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_nodeSum :
  ∀ (f : ℝ → ℝ) (x θ : ℝ) (m : ℕ), 0 < θ →
    (∀ k : ℕ, 0 ≤ ((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ))))) →
    ∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂(Measure.map (fun u : ℝ => -Real.log u) ((∑ k ∈ Finset.range (m + 1), (((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ))))).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict (Set.Ioi 0)))
    = ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ)))) * ((k : ℝ) / m) ^ θ := by
  sorry

end Kyprianou.Ch09
