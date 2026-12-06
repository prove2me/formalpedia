-- Prove2me | Theorems.hex_03.hex_b4.Thm_MW17_ClaimU_key_between
-- name    : MW17.ClaimU.key_between
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T05:17:14.46284+00:00
-- url     : https://prove2.me/theorems/03b4596b-447b-49b7-9502-421cdaa6db34
-- title:
--   Between $\ell$ and a visible glue $k$, every odd line meets $P$ in a lowest visible glue with index in $(p_1,k)$
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, $\mathcal S$ is a planar aTAM system with tile set $U$, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation of $\mathcal S$-configurations as $\mathcal T_N$-tiles. Let $P$ be a path of $\mathcal S$ whose last tile is strictly higher than all others. Let $x_2$ be odd, let $p_1$ be a lowest glue of $P$ on the line of doubled abscissa $x_2$, let the glue $k$ of $P$ be visible, and let the glue $k$ lie beyond $x_2$ in the direction of the step of $P$ at $p_1$. Then for every odd $X$ strictly between $x_2$ and the doubled abscissa of the glue $k$ there is a glue $g$ of $P$ with `VisibleGlueOn P X g` (a lowest glue of $P$ on that line) and $p_1<g<k$.
--
--   **Formalization Note** Coordinates, `VisibleGlueOn` and `Visible` are as in `MW17.ClaimU.claimU`.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Section 6, combination argument (pp. 33-42); tile 142ce52f3, Tile/MW17/Lemmas/ClaimU.lean.

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17.ClaimU

open Tile Tile.ATAM MW17

universe u

/-- KEY^ε, between part: on an odd line strictly between `l` and the line of glue `k`, `P` has
a lowest glue, and its index lies in `(p1, k)`. -/
theorem key_between {Label : Type u} [DecidableEq Label] {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    {p1 k : ℕ} {x2 X : ℤ} (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn P x2 p1) (hk : Visible P k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0)) :
    ∃ g, VisibleGlueOn P X g ∧ p1 < g ∧ g < k := by sorry

end MW17.ClaimU
