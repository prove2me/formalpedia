-- Prove2me | Theorems.hex_eb.hex_fd.Thm_MRW20_cor_1_2_ray_omega
-- name    : MRW20.cor_1_2_ray_omega
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:19:50.580125+00:00
-- url     : https://prove2.me/theorems/ebfd36fe-9806-4da5-95f3-5cf610c21d3e
-- title:
--   Corollary 1.2, infinite paths with coherent pumping (extension)
-- statement:
--   Let $\mathcal H=(T,1)$ be a temperature-1 2HAM system and $R=R_0R_1R_2\cdots$ a one-way-infinite path every finite prefix of which is producible by $\mathcal H$, with all terms as in Corollary 1.2 (milestone `MRW20.cor_1_2`). If two tiles of $R$ differ by at least $(88|T|)^{4|T|+1}-1$ in the $x$-coordinate or in the $y$-coordinate, then for some finite prefix $Q$ of $R$, there are indices $i<j$, an assembly $\alpha$, a vector $v$ and a sequence $\alpha_0\subseteq\alpha_1\subseteq\cdots$ of assemblies, each separately producible (each has its own finite combination history; an inclusion $\alpha_n\subseteq\alpha_{n+1}$ need not be a single combination step), whose union is $\alpha$, such that $\alpha$ consists exactly of the tiles of the pumping of $Q$ between $i$ and $j$, translated by $v$; or some producible supertile has a representative and a vector $v$ placing $R_0$ at its position in $R+v$ and, in the same frame, a tile different from $R_n$ at the position of $R_n+v$ for some $n$.
--
--   This combines the two extensions of Corollary 1.2 (infinite source path, coherent countable-limit pumping); it is not printed in the paper as a separate statement.
--
--   *Formalization Note.* The paper gives only informal 2HAM definitions and refers
--   to [6, 8, 15]. The formal choices are: supertiles are translation classes of legal assemblies (inventory,
--   nonempty connected support, $1$-stable; no finiteness field), combination is disjoint translation with a
--   connected $1$-stable union, and production is the inductive closure from single tiles. Path
--   producibility means occurrence inside a produced supertile. The fragility witness is anchored at the
--   first tile of $P$ in one frame; this is stronger than an unanchored translated conflict, which could be
--   produced in an unrelated frame. Threshold: the paper prints "height or width at least
--   $(88|T|)^{4|T|+1}$". As in Theorem 1.1 (errata S16) the nodes assume coordinate extent at least
--   $(88|T|)^{4|T|+1}-1$. If width counts occupied columns, this is exactly the printed hypothesis; if width is
--   read as the coordinate extent itself, the nodes are a one-unit strengthening and the printed form follows
--   by monotonicity. The same holds for the three extensions. In `cor_1_2` the
--   pumped ray's prefixes may be produced by different supertiles; the source upgrades this to the coherent
--   omega form (`omegaPumpable_of_prefixPumpable`), which is why the omega nodes are proved from the
--   prefix nodes.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Corollary 1.2 with Definition 1; Appendix A. Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.corollary_1_2_ray_omega (Tile/MRW20/Corollary12Headline.lean).

import Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_b9.hex_1b.Def_Tile_MRW20_Corollary12
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem cor_1_2_ray_omega.{u} {Label : Type u} [DecidableEq Label]
    (H : Tile.TwoHAM.System 2 Label)
    (R : Tile.ATAM.Paths.TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      Tile.MRW20.RayExtentAtLeast R 0 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        Tile.MRW20.RayExtentAtLeast R 1 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayOmegaPumpable R ∨ H.RayFragile2HAM R := by sorry
end MRW20
