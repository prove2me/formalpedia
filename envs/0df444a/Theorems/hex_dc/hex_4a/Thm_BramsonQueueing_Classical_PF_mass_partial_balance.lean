-- Prove2me | Theorems.hex_dc.hex_4a.Thm_BramsonQueueing_Classical_PF_mass_partial_balance
-- name    : BramsonQueueing.Classical.PF.mass_partial_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:09:40.078215+00:00
-- url     : https://prove2.me/theorems/dc4a5981-8063-4413-b6cd-b9fb82101357
-- title:
--   Partial balance of a product-form station
-- statement:
--   Let $D$ be a valid station, $\alpha_k\in[0,\infty)$ class arrival rates and $\pi$ the product-form weights of (2.20)/(2.32) with these rates. For every queue state $x$,
--
--   $$\sum_{x'}\pi(x')\Big(q^{D}_{\mathrm{int}}(x',x)+\sum_k\alpha_k\,\beta^{D}_k(x',x)\Big)=\pi(x)\Big(\sum_k\sum_y q^{D}_k(x,y)+\sum_y q^{D}_{\mathrm{int}}(x,y)\Big),$$
--
--   where $\beta^D_k(x',x)$ is the probability that an arriving class-$k$ job turns $x'$ into $x$, $q^D_k$ is the class-$k$ exit rate and $q^D_{\mathrm{int}}$ is the rate of internal stage changes.
--
--   Together with the reversed-arrival identity this is the global balance of the isolated node: the flux into $x$ by arrivals and stage changes equals the flux out of $x$ by exits and stage changes. It encodes (2.26)–(2.28) (Kelly type, using $\sum_i\beta(i,n)=\sum_i\delta(i,n)=1$) and (2.35)–(2.37) (symmetric type, using $\beta=\delta$) in Bramson's Chapter 2.
--
--   **Formalization Note** `D.node.insert`, `D.node.remove` and `D.node.internal` are the platform node rates; sums over states are over valid queue states.
-- source:
--   Bramson, Stability of Queueing Networks (LNM 1950, 2008), Ch. 2, (2.26)-(2.28) pp. 30-31 and (2.35)-(2.37) p. 36 (PDF pp. 38-39, 44)

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations

open scoped NNReal ENNReal
namespace BramsonQueueing.Classical

theorem PF.mass_partial_balance {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (x : D.State) :
    ∑' x', D.mass α x' * (D.node.internal x' x + ∑ k, α k * D.node.insert k x' x) =
      D.mass α x * ((∑ k, ∑' y, D.node.remove k x y) + ∑' y, D.node.internal x y) := by sorry

end BramsonQueueing.Classical
