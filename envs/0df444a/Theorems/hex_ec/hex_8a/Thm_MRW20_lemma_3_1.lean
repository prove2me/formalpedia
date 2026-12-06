-- Prove2me | Theorems.hex_ec.hex_8a.Thm_MRW20_lemma_3_1
-- name    : MRW20.lemma_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:20:17.043762+00:00
-- url     : https://prove2.me/theorems/ec8a7e66-bf80-4527-b35e-7fe8b5754212
-- title:
--   Lemma 3.1 (Shield lemma): pumpable with the shield vector, or fragile
-- statement:
--   Let $\mathcal T=(T,\sigma,1)$ and a producible path $P$ be as in
--   Theorem 1.1. Write $\operatorname{glue}(P_aP_{a+1})$ for the glue between consecutive tiles and
--   $\overrightarrow{P_aP_b}$ for the displacement from $P_a$ to $P_b$. A triple of integers $(i,j,k)$ with
--   $0\le i<j\le k<|P|-1$ is a *shield* for $P$ when three conditions hold:
--
--   1. $\operatorname{glue}(P_iP_{i+1})$ and $\operatorname{glue}(P_jP_{j+1})$ carry the same glue on their
--      east faces, point east, and are visible from the south. That is, the vertical ray to the south from
--      the glue's midpoint meets neither $P$ nor $\sigma$ (nor the bond between $\sigma$ and $P_0$).
--   2. $\operatorname{glue}(P_kP_{k+1})$ is visible from the north; let $\ell_k$ be its northern visibility
--      ray.
--   3. The polygonal curve through the tile centres of $P_i,\dots,P_k$ meets the translated open ray
--      $\ell_k+\overrightarrow{P_jP_i}$ nowhere except possibly at its base point.
--
--   If $(i,j,k)$ is a shield for $P$, then $P$ is pumpable with pumping vector
--   $\overrightarrow{P_iP_j}$ or $P$ is fragile:
--   $$\exists\,p<q<|P|:\ P \text{ pumps between } p \text{ and } q\ \wedge\ \overrightarrow{P_pP_q}=\overrightarrow{P_iP_j}\qquad\text{or}\qquad P\text{ is fragile}.$$
--
--   This is the main technical tool of the paper. Section 4 reduces Theorem 1.1 to finding a shield in a
--   long path; the Shield lemma then concludes. Its proof (Section 3) builds a cut and a workspace from the
--   shield and runs an induction on contacts between the path and its translates.
--
--   *Formalization Note.* This node exports only the first sentence of the printed Lemma 3.1. The printed
--   "Moreover" clause (fragility implies a conflicting path inside the workspace) is false when pumping and
--   fragility coexist (errata S43; four-type counterexample in the ledger). Its repaired form, pump with the
--   shield vector or a workspace conflict witness, is the separate milestone `MRW20.lemma_3_1_full`
--   (source `Tile.MRW20.lemma_3_1_full`), from which this node follows. Visibility uses open rays
--   and counts the seed–$P_0$ bond as an obstacle (S02, S03); $j=k$ is allowed (Claim 3.11). The repaired route selector
--   (S20, S50, S52) and the other proof-local repairs are internal and add no hypothesis.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Lemma 3.1, first sentence (Section 3; Definition 7; proof in Section 3.3). Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.lemma_3_1 (Tile/MRW20/Headline.lean).

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem lemma_3_1.{u} {Label : Type u} [DecidableEq Label] :
    ∀ (S : Tile.ATAM.System 2 Label), S.TemperatureOne →
      ∀ (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw), Tile.MRW20.ProduciblePath S P →
        ∀ (i j k : ℕ), Tile.MRW20.IsShield S P i j k →
          (∃ (p q : ℕ) (hpq : p < q) (hq : q < P.nodes.length),
              Tile.MRW20.PumpsAt S P p q hpq hq ∧
                Tile.MRW20.pathPos P q - Tile.MRW20.pathPos P p =
                  Tile.MRW20.pathPos P j - Tile.MRW20.pathPos P i) ∨
            Tile.MRW20.FragilePath S P := by sorry
end MRW20
