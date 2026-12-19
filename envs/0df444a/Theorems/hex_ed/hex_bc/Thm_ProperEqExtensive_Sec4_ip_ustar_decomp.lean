-- Prove2me | Theorems.hex_ed.hex_bc.Thm_ProperEqExtensive_Sec4_ip_ustar_decomp
-- name    : ProperEqExtensive.Sec4.ip_ustar_decomp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:28:41.733831+00:00
-- url     : https://prove2.me/theorems/edbc359a-2067-5b96-a88f-8705e667842a
-- title:
--   Sequence-form utility $=u^*[\varnothing]-\sum_\sigma x[\sigma](u^*[p_\sigma]-u^*[\sigma])$
-- statement:
--   This decomposes the utility of a sequence-form strategy into the best achievable utility minus the losses at the actions it plays.
--
--   Let $(\Sigma,\mathcal J)$ be a tree-form decision problem with root sequence $\varnothing$ and sequence-form polytope $X$. For a sequence $\sigma\ne\varnothing$, let $p_\sigma$ be its parent sequence ($\sigma=ja$ with $p_\sigma=p_j$), and set $p_\varnothing=\varnothing$. For $u\in\mathbb R^\Sigma$, let
--   $$u^*[\sigma]=\max\{\langle u,x\rangle : x\in X,\ x[\sigma]=1\}$$
--   be the best utility of a strategy playing to $\sigma$, as in LP (3). Then for every $x\in X$,
--   $$\langle u,x\rangle \;=\; u^*[\varnothing]\;-\;\sum_{\sigma\in\Sigma}x[\sigma]\,\bigl(u^*[p_\sigma]-u^*[\sigma]\bigr).$$
--
--   Each term $u^*[p_\sigma]-u^*[\sigma]\ge 0$ is the loss incurred by playing the action leading to $\sigma$ instead of an optimal action at its decision point, with optimal play afterwards. In particular, $x$ is a best response to $u$ exactly when every sequence it plays with positive probability has $u^*[\sigma]=u^*[p_\sigma]$. This is the quantitative form of the observation, used in Section 4, that the values $u^*[\sigma]$ rank the sequences by how costly it is to play them.
--
--   **Formalization Note** $p_\sigma$ is `T.pseq σ`, $u^*$ is `T.ustar u`, and $\langle u,x\rangle$ is `ip u x`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, LP (3) and the discussion of u*(σ) (pp. 9-10, PDF pp. 11-12).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ip_ustar_decomp (T : TFDP) (u x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) :
    ip u x = T.ustar u T.root + ∑ σ, x σ * (T.ustar u σ - T.ustar u (T.pseq σ)) := by sorry

end ProperEqExtensive.Sec4
