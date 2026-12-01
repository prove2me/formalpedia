-- Prove2me | Theorems.hex_f8.hex_bc.Thm_Plinko_sampler_multinomial
-- name    : Plinko.sampler_multinomial
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:22:43.910942+00:00
-- url     : https://prove2.me/theorems/f8bc17c3-2732-5b69-a6c6-efb80a2242a1
-- title:
--   The tree sampler has multinomial loads
-- statement:
--   Let $m\ge1$, let $R$ be a nonempty finite set and let $\mathrm{binom}$ be an exact binomial sampler for $c\le n$, $0<a<b\le m$. If $F$ is a uniformly random function from tree nodes to $R$, then for every vector $\ell\in\mathbb{N}^m$,
--   $$\Pr_F\big[(|S^{-1}_{\kappa_F}(y)|)_{y\in[m]}=\ell\big]=\Pr_{f:[n]\to[m]}\big[(|f^{-1}(y)|)_{y\in[m]}=\ell\big],$$
--   that is, the load vector of the tree sampler with ideal randomness has exactly the multinomial distribution $\mathrm{MN}(n,m)$.

import Definitions.hex_b2.hex_a6.Def_Plinko

namespace Plinko

/-- With an ideal random function and an exact binomial sampler, the load vector
`(|S⁻¹(κ, 0)|, …, |S⁻¹(κ, m-1)|)` of the tree sampler has exactly the multinomial distribution
`MN(n, m)`, i.e. the law of the load vector of a uniformly random `f : [n] → [m]`. -/
theorem sampler_multinomial {n m : ℕ} [NeZero m] {R : Type*} [Fintype R] [Nonempty R]
    (binom : ℕ → ℕ → ℕ → R → ℕ) (hb : ExactBinomial R binom n m) (l : Fin m → ℕ) :
    prob (fun F : NodeIdx n m → R =>
        (fun y : Fin m => (sampleInv (idealSplits binom F) y : Finset (Fin n)).card) = l) =
      prob (fun f : Fin n → Fin m => loads f = l) := by
  sorry

end Plinko
