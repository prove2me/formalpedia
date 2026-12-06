-- Prove2me | Theorems.hex_b9.hex_0d.Thm_MW17_ClaimU_claimU
-- name    : MW17.ClaimU.claimU
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T05:17:05.458376+00:00
-- url     : https://prove2.me/theorems/b90df883-496c-487c-acaf-d58b42c8a00b
-- title:
--   Claim U: an enclosing branch keeps the visible glues of $P$ between $\ell$ and the glue $k$
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, $\mathcal S$ is a planar aTAM system with tile set $U$, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation of $\mathcal S$-configurations as $\mathcal T_N$-tiles. Let $P$ and $D$ be lists of positioned tiles and $E=P_{0..k}D_{0..|D|-2}$, and suppose $E$ is a path of $\mathcal S$, $|D|\ge2$, $k+1<|P|$, the first tile of $D$ sits at the position of $P_{k+1}$, and $p_1<k$. Let $x_2$ be odd with $p_1$ a lowest glue of $E$ on the line of doubled abscissa $x_2$ (`VisibleGlueOn`), let the glue $k$ be visible in $E$ (Definition 5.1, horizontal glues), let the steps of $P$ at $k$ and at $p_1$ go in the same horizontal direction, and let the glue $k$ lie beyond $x_2$ in that direction. Then for every odd $X$ strictly between $x_2$ and the doubled abscissa of the glue $k$, if $g<k$ is a lowest glue of $P$ on the line of doubled abscissa $X$, then $g$ is also a lowest glue of $E$ on that line.
--
--   **Formalization Note** Coordinates are doubled: glue $i$ of a path has doubled midpoint $\mathrm{mid2}(P,i)=p_i+p_{i+1}$. `VisibleGlueOn P X g` says that $g$ is a glue of $P$ with doubled abscissa $X$ and that no other glue of $P$ on that line is lower; `Visible P k` is Definition 5.1 restricted to horizontal glues (no other glue midpoint of $P$ lies on or below it on its column).
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Section 6, combination argument (pp. 33-42), the step that the visible glues of $P$ on the lines between $\ell$ and the enclosed glue survive the splice; tile 142ce52f3, Tile/MW17/Lemmas/ClaimU.lean.

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17.ClaimU

open Tile Tile.ATAM MW17

universe u

/-- **Claim U** for one line `X`, list form. -/
theorem claimU {Label : Type u} [DecidableEq Label] {S : System 2 Label} {P D : List (PTile Label)} {k p1 g : ℕ} {x2 X : ℤ}
    (hE : IsPath S (P.take (k + 1) ++ D.dropLast)) (hD2 : 2 ≤ D.length)
    (hk : k + 1 < P.length) (hD0 : (tl D 0).1 = ps P (k + 1)) (hp1k : p1 < k)
    (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn (P.take (k + 1) ++ D.dropLast) x2 p1)
    (hvisk : Visible (P.take (k + 1) ++ D.dropLast) k)
    (hdirk : ps P (k + 1) 0 - ps P k 0 = ps P (p1 + 1) 0 - ps P p1 0)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0))
    (hg : VisibleGlueOn P X g) (hgk : g < k) :
    VisibleGlueOn (P.take (k + 1) ++ D.dropLast) X g := by sorry

end MW17.ClaimU
