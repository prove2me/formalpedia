-- Prove2me | Theorems.hex_dc.hex_02.Thm_ProperEqExtensive_Sec5_twoPerPath_not_polymatrix
-- name    : ProperEqExtensive.Sec5.twoPerPath_not_polymatrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:37:15.760936+00:00
-- url     : https://prove2.me/theorems/dc024ce9-ba74-5104-9c45-7a341293cc19
-- title:
--   At most two players per path does not imply polymatrix
-- statement:
--   The sufficient condition for polymatrix games stated after Lemma 5.4 fails for three or more players: a game in which every root-to-leaf path contains decision points of at most two players need not be polymatrix.
--
--   The source defines an extensive-form game to be polymatrix if each $u_i(x_i,x_{-i})$ is linear in both $x_i$ and $x_{-i}$, and adds: "In particular, this holds if each root-to-leaf path contains only decision points for at most two players."
--
--   The theorem states that this implication is false. There is an extensive-form game $\Gamma$ in which, for every leaf $z$, at most two players have a non-empty last sequence $\sigma_k(z)\neq\varnothing$ (equivalently, the path to $z$ meets decision points of at most two players), but $\Gamma$ is not polymatrix. For some player $i$, no matrices $A_{ij}$ satisfy $u_i(x)=\sum_{j\neq i}x_i^\top A_{ij}x_j$ on $\prod_k X_k$.
--
--   The witness has three players: player $0$ has no decision points, while players $1$ and $2$ each choose once between two actions. A single leaf, reached when both play their first action, pays $1$ to player $0$. Then $u_0(x)=x_1[a]\,x_2[b]$ is bilinear in $(x_1,x_2)$, hence not linear in $x_{-0}$, although the path to the leaf meets decision points of only two players.
--
--   The condition does suffice for two-player games, and more generally whenever every leaf with a nonzero payoff to player $i$ is reached through decision points of at most one player other than $i$.
--
--   **Formalization Note** In sequence form, the path to a leaf meets a decision point of player $k$ exactly when its last sequence $\sigma_k(z)$ is not the root sequence. Polymatrix is `EFG.IsPolymatrix`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), paragraph after Lemma 5.4 ('In particular, this holds if each root-to-leaf path contains only decision points for at most two players'), p. 14 (PDF p. 16).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem twoPerPath_not_polymatrix :
    ¬ ∀ Γ : EFG, (∀ t ∈ Γ.terms, (Finset.univ.filter (fun k => t.seq k ≠ (Γ.T k).root)).card ≤ 2) →
      Γ.IsPolymatrix := by sorry

end ProperEqExtensive.Sec5
