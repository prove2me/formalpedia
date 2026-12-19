-- Prove2me | Theorems.hex_f7.hex_7f.Thm_ProperEqExtensive_Sec4_seqProperBR_subopt_mass
-- name    : ProperEqExtensive.Sec4.seqProperBR_subopt_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:32:59.252701+00:00
-- url     : https://prove2.me/theorems/f77fda01-47e6-5e4b-82bc-02f32be8d6d8
-- title:
--   $\varepsilon$-sequentially proper best responses put mass $\le\varepsilon d$ on suboptimal sequences
-- statement:
--   Let $X\subset\mathbb R^{\Sigma}$ be the sequence-form polytope of a tree-form decision problem with $|\Sigma|=d$ sequences, let $u$ be a utility vector, and let $u^\ast(\sigma)$ be the value of LP (3). Let $\varepsilon\ge0$ and let $x$ be an $\varepsilon$-sequentially proper best response to $u$ (Section 4): $x\in X$ is fully mixed and $x[\sigma]\le\varepsilon\,x[\sigma']$ whenever $u^\ast(\sigma)<u^\ast(\sigma')$. Call $\sigma$ *suboptimal* if $u^\ast(\sigma)<u^\ast(\sigma')$ for some $\sigma'$. Then
--
--   $$\sum_{\sigma\ \text{suboptimal}}x[\sigma]\ \le\ \varepsilon\,d .$$
--
--   So the reach probabilities of sequences that are worse to commit to than some other sequence are $O(\varepsilon)$ in total. This is the sequence-form analogue of the normal-form estimate for Definition 2.4.
--
--   **Formalization Note** The hypothesis is `TFDP.IsSeqProperBR u ε x`, and $d$ is `T.m`. The bound $x[\sigma']\le1$ used in the proof follows from the sequence-form constraints by induction on depth.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, pp. 9-10 (PDF pp. 11-12): LP (3) and eps-sequentially proper best responses.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperBR_subopt_mass (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin T.m → ℝ) (hx : T.IsSeqProperBR u ε x) :
    ∑ σ ∈ Finset.univ.filter (fun σ => ∃ σ', T.ustar u σ < T.ustar u σ'), x σ ≤ ε * T.m := by sorry

end ProperEqExtensive.Sec4
