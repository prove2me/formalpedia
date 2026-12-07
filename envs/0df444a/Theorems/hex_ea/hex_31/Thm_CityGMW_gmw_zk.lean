-- Prove2me | Theorems.hex_ea.hex_31.Thm_CityGMW_gmw_zk
-- name    : CityGMW.gmw_zk
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:06.723876+00:00
-- url     : https://prove2.me/theorems/ea31a6bf-1861-58f5-aba6-dd51d60091a8
-- title:
--   GMW 3-colouring: computational zero knowledge from vector hiding
-- statement:
--   Let $\varphi$ be a proper 3-colouring of an edge list $E$ with $m=|E|\ge 1$. For every malicious verifier $V^*$, every distinguisher $D$ and every $t\ge 0$, the rewinding simulator `zkSim V* t` satisfies
--   $$\mathrm{advZK}(D) \le 2\left(1-\tfrac1m\right)^t + \left(\tfrac{t(t-1)}{2m}+t\right)\varepsilon_1 + t\,\varepsilon_D,$$
--   where $\varepsilon_1$ and $\varepsilon_D$ are the vector-hiding advantages of the fixed reductions `zkRed φ V* Distinguisher.one` and `zkRed φ V* D`. The simulator and the reductions are fixed before $V^*$ and $D$ are quantified and use them only as black boxes.
-- source:
--   Goldreich, Micali, Wigderson, Proofs that yield nothing but their validity or all languages in NP have zero-knowledge proof systems, J. ACM 38(3), 1991, https://doi.org/10.1145/116825.116852, Section 4 (graph 3-colourability protocol)

import Definitions.hex_eb.hex_cd.Def_CityGMW

namespace CityGMW

/-- **Computational zero knowledge against malicious verifiers.** Let `φ` be a proper
3-colouring of a edge list `E` with at least one edge, `m = |E|`. For every verifier `V*`, every
distinguisher `D` and every number of attempts `t`, the rewinding simulator `zkSim V* t`
satisfies
`advZK ≤ 2 (1 - 1/m)^t + (t (t-1) / (2m) + t) · ε₁ + t · ε_D`,
where `ε₁` and `ε_D` are the vector-hiding advantages of the fixed reductions
`zkRed φ V* 1` and `zkRed φ V* D`. -/
theorem gmw_zk {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (φ : V → Fin 3) (hφ : Proper E φ) [Nonempty (Edge E)]
    (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) (t : ℕ) :
    advZK Cm φ Vf t D ≤
      2 * (1 - 1 / (E.card : ℝ)) ^ t +
      ((t : ℝ) * (t - 1) / (2 * E.card) + t) * advVHide Cm (zkRed Cm φ Vf (Distinguisher.one _)) +
      (t : ℝ) * advVHide Cm (zkRed Cm φ Vf D) := by
  sorry

end CityGMW
