-- Prove2me | Theorems.hex_fa.hex_9b.Thm_Plinko_perm_compose_uniform
-- name    : Plinko.perm_compose_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:22:42.933839+00:00
-- url     : https://prove2.me/theorems/fa9b00bd-dba6-5bcc-afcd-581290387e02
-- title:
--   Permuting a multinomial sampler gives a random function
-- statement:
--   Let $K$ be a finite set and $(S_k)_{k\in K}$ a family of functions $[n]\to[m]$ whose load vector, for uniform $k\in K$, has the same distribution as that of a uniformly random function $[n]\to[m]$. Then for a uniform permutation $\sigma$ of $[n]$ and an independent uniform $k\in K$, the function $x\mapsto S_k(\sigma(x))$ is uniformly distributed: for every $f:[n]\to[m]$,
--   $$\Pr_{\sigma,k}\big[S_k\circ\sigma=f\big]=m^{-n}.$$

import Definitions.hex_b2.hex_a6.Def_Plinko

namespace Plinko

/-- Composing a uniformly random permutation with any keyed family of functions whose load
vector is distributed as `MN(n, m)` gives a uniformly random function `[n] → [m]`. -/
theorem perm_compose_uniform {n m : ℕ} {K : Type*} [Fintype K] (S : K → Fin n → Fin m)
    (hS : ∀ l : Fin m → ℕ,
      prob (fun k : K => loads (S k) = l) = prob (fun f : Fin n → Fin m => loads f = l))
    (f : Fin n → Fin m) :
    prob (fun p : Equiv.Perm (Fin n) × K => (fun x => S p.2 (p.1 x)) = f) = 1 / (m : ℝ) ^ n := by
  sorry

end Plinko
