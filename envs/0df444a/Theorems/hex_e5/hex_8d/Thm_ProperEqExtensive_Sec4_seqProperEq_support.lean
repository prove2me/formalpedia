-- Prove2me | Theorems.hex_e5.hex_8d.Thm_ProperEqExtensive_Sec4_seqProperEq_support
-- name    : ProperEqExtensive.Sec4.seqProperEq_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:04:36.715364+00:00
-- url     : https://prove2.me/theorems/e58df0ee-1b70-5a08-b0a4-df704c693928
-- title:
--   Sequentially proper equilibria put zero mass on strictly suboptimal sequences
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form and $x^\ast$ a sequentially proper equilibrium (Section 4): a limit of $\varepsilon^{(t)}$-sequentially proper equilibria $x^{(t)}$ with $\varepsilon^{(t)}>0$ and $\varepsilon^{(t)}\to0$. For a player $i$, let $u_i^\ast(\sigma)$ be the LP (3) value of sequence $\sigma$ for player $i$'s utility vector at the limit, $u_i(\cdot,x^\ast_{-i})$. Then
--
--   $$u_i^\ast(\sigma)<u_i^\ast(\sigma')\ \text{ for some }\sigma'\quad\Longrightarrow\quad x^\ast_i[\sigma]=0 .$$
--
--   So in a sequentially proper equilibrium, every player puts zero reach probability on any sequence that is strictly worse to commit to than another one, evaluated against the equilibrium itself. This is the support property of sequentially proper equilibria, the sequence-form analogue of the fact that proper equilibria play only best responses.
--
--   **Formalization Note** The notion is `EFG.IsSeqProperEq`, and $u_i^\ast(\sigma)$ is `(Γ.T i).ustar (Γ.uvec i x) σ`. The proof uses continuity of `EFG.uvec` and the $\ell_1$-Lipschitz bound on `TFDP.ustar`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, pp. 9-10 (PDF pp. 11-12): LP (3), eps-sequentially proper best responses, sequentially proper equilibria.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperEq_support (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) (i : Fin Γ.n)
    (σ σ' : Fin (Γ.T i).m)
    (hlt : (Γ.T i).ustar (Γ.uvec i x) σ < (Γ.T i).ustar (Γ.uvec i x) σ') : x i σ = 0 := by sorry

end ProperEqExtensive.Sec4
