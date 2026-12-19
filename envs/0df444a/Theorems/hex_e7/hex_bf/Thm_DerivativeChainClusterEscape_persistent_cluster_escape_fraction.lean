-- Prove2me | Theorems.hex_e7.hex_bf.Thm_DerivativeChainClusterEscape_persistent_cluster_escape_fraction
-- name    : DerivativeChainClusterEscape.persistent_cluster_escape_fraction
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:46:04.345631+00:00
-- url     : https://prove2.me/theorems/e7bfdfe6-12ba-5a2a-99b7-3485dead5d18
-- title:
--   Escape bound when a fixed fraction of the cluster is consumed
-- statement:
--   **Setting.** Let $p\in\mathbb C[X]$, $c\in\mathbb C$, $\varepsilon,G\in\mathbb R$ and $k,r,J\in\mathbb N$. The *persistent cluster* hypothesis says that for every $d\le J$, counting multiplicity, $p^{(d)}$ has exactly $k-d$ roots with $|w-c|\le\varepsilon$ and exactly $r$ roots with $|w-c|>\varepsilon$, and the latter all satisfy $|w-c|\ge G$.
--
--   Start at $x$ and move through roots of $p^{(J-1)},p^{(J-2)},\dots,p$. From $z$, the next root $w$ of $P$ is chosen with probability proportional to $m_P(w)/|w-z|^2$, where $m_P$ is multiplicity (if $P(z)=0$ the path stays at $z$). Let $\mathbb P_{\mathrm{esc}}$ be the probability that the path is ever outside the disk $|w-c|\le\varepsilon$ during these $J$ steps.
--
--   **Claim.** Assume $0\le\varepsilon<G$, $J\le k$, $|x-c|\le\varepsilon$, $0\le\theta<1$ and $J\le\theta k$. Then
--   $$\mathbb P_{\mathrm{esc}}\le\frac{4r\varepsilon^2}{(G-\varepsilon)^2}\cdot\frac{\theta}{1-\theta}.$$
-- source:
--   Derivative-chain formalization, Lean module EscapeCorollaries (October 2026).

import Mathlib
import Definitions.hex_62.hex_e0.Def_DerivativeChainAnalytic_ClusterEscapeStatements
set_option autoImplicit false
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape

set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
open DerivativeChainClusterEscape

theorem DerivativeChainClusterEscape.persistent_cluster_escape_fraction (p : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (k r J : ℕ) (hε : 0≤ε) (hgap : ε<G) (hJ : J≤k) (hx : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) (θ : ℝ)
    (hθ : 0≤θ) (hθ1 : θ<1) (hconsume : (J:ℝ)≤θ*(k:ℝ)) :
    escapeProbability (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε)^2)*(θ/(1-θ)) := by sorry
