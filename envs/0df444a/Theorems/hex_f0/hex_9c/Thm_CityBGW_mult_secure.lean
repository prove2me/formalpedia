-- Prove2me | Theorems.hex_f0.hex_9c.Thm_CityBGW_mult_secure
-- name    : CityBGW.mult_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:19:33.548166+00:00
-- url     : https://prove2.me/theorems/f09cfbd0-343d-5106-b3bb-101c68e2b067
-- title:
--   GRR multiplication is perfectly secure
-- statement:
--   Let $n\ge2t+1$, let $\alpha_0,\dots,\alpha_{n-1}\in F$ be distinct and nonzero, and let $T$ be a set of at most $t$ parties. There is a simulator $\mathrm{Sim}$, depending only on $\alpha$ and $T$, which receives $T$'s input shares, $T$'s output shares and random coins, such that for all secrets $s_a,s_b$, all coefficient vectors $c_a,c_b\in F^t$, every view $v$ and every output vector $w\in F^n$:
--   $$\Pr_r\bigl[(\mathrm{view}_T,\ \mathrm{out})=(v,w)\bigr]=\Pr_{e,\rho}\bigl[(\mathrm{Sim}((a_k,b_k)_{k\in T},\,\mathrm{share}(s_as_b,e)|_T,\,\rho),\ \mathrm{share}(s_as_b,e))=(v,w)\bigr],$$
--   where $a=\mathrm{share}(s_a,c_a)$, $b=\mathrm{share}(s_b,c_b)$, $r$ is uniform protocol coins, and $(e,\rho)$ is uniform in $F^t\times F^{n\times t}$.

import Mathlib
import Definitions.hex_92.hex_de.Def_CityBGW

namespace CityBGW

theorem mult_secure {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) (hn : 2 * t + 1 ≤ n) (T : Finset (Fin n)) (hT : T.card ≤ t) :
    ∃ sim : (T → F × F) → (T → F) → Coins n t F → View n t F T,
      ∀ (sa sb : F) (ca cb : Fin t → F) (v : View n t F T) (w : Fin n → F),
        prob (fun r : Coins n t F =>
            (view α T (share α sa ca) (share α sb cb) r,
              mulOut α (share α sa ca) (share α sb cb) r) = (v, w)) =
        prob (fun p : (Fin t → F) × Coins n t F =>
            (sim (fun k => (share α sa ca k, share α sb cb k))
                (fun k => share α (sa * sb) p.1 k) p.2,
              share α (sa * sb) p.1) = (v, w)) := by sorry

end CityBGW
