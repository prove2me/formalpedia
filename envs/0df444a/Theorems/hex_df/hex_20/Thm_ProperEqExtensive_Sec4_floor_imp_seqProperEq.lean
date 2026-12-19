-- Prove2me | Theorems.hex_df.hex_20.Thm_ProperEqExtensive_Sec4_floor_imp_seqProperEq
-- name    : ProperEqExtensive.Sec4.floor_imp_seqProperEq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:20:19.623488+00:00
-- url     : https://prove2.me/theorems/df20f544-02b1-5479-868e-714698141fe1
-- title:
--   LP (4) solutions are $\varepsilon'$-sequentially proper equilibria for all $\varepsilon'\ge\varepsilon$
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form and let $0<\varepsilon\le\varepsilon'$. Suppose a profile $x$ satisfies, for every player $i$, the LP (4) conditions of Section 4 (writing $d_i=|\Sigma_i|$):
--
--   1. $x_i\in X_i$, the sequence-form polytope of player $i$;
--   2. $x_i[\sigma]\ge(\varepsilon/2)^{d_i}$ for every sequence $\sigma$;
--   3. $x_i[\sigma]\le\varepsilon\,x_i[\sigma']$ whenever $u_i^\ast(\sigma)<u_i^\ast(\sigma')$, where $u_i^\ast$ is computed from player $i$'s utility vector at $x$.
--
--   Then $x$ is an $\varepsilon'$-sequentially proper equilibrium: every $x_i$ is fully mixed and
--
--   $$u_i^\ast(\sigma)<u_i^\ast(\sigma')\ \Longrightarrow\ x_i[\sigma]\le\varepsilon'\,x_i[\sigma'] .$$
--
--   This records two facts used after Lemma 4.1. First, solutions of LP (4) are $\varepsilon$-sequentially proper best responses, because the coordinate floor is positive. Second, the notion is monotone in $\varepsilon$: an $\varepsilon$-sequentially proper equilibrium is $\varepsilon'$-sequentially proper for every $\varepsilon'\ge\varepsilon$.
--
--   **Formalization Note** The hypothesis is `EFG.IsEpsSeqProperEqFloor ε x` and the conclusion `EFG.IsEpsSeqProperEq ε' x`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 10 (PDF p. 12): LP (4) and the definition of eps-sequentially proper best responses / equilibria.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem floor_imp_seqProperEq (Γ : EFG) (ε ε' : ℝ) (hε : 0 < ε) (hεε' : ε ≤ ε')
    (x : Γ.Profile) (hx : Γ.IsEpsSeqProperEqFloor ε x) : Γ.IsEpsSeqProperEq ε' x := by sorry

end ProperEqExtensive.Sec4
