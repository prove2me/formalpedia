-- Prove2me | Theorems.hex_80.hex_73.Thm_MW17_term1_terminal_extension_low
-- name    : MW17.term1_terminal_extension_low
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:22:50.630741+00:00
-- url     : https://prove2.me/theorems/80739444-e377-4624-97df-a1009b685598
-- title:
--   Terminal extension: a producible assembly below $h$ that blocks every $h$-successful path grows into a terminal assembly entirely below $h$
-- statement:
--   Throughout, $\mathcal S=(S,\sigma,1)$ is a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function; write $k=|S|$. Fix an integer $N\ge 20(k+1)$, a scale factor $m\ge 1$ and an $m$-block representation $R$ that reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of the flipped-L system $\mathcal T_N$ (Definition 3.1: a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever). Assume that $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$: the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$, and every producible assembly of $\mathcal S$ maps cleanly under $R$. Write $h=10m$.
--
--   A path is **$h$-successful** if it grows from the seed of $\mathcal S$ and its last tile is its only tile at height $y=h$; a path **conflicts** with an assembly $\alpha$ if at some position occupied by $\alpha$ it places a tile type different from the one of $\alpha$.
--
--   Let $\alpha$ be a producible assembly of $\mathcal S$ with no tile at height $h$ that conflicts with every $h$-successful path. Then $\alpha$ extends to a producible terminal assembly lying strictly below height $h$:
--   $$\exists\,\beta\in\mathcal A_\square[\mathcal S]:\qquad \alpha\sqsubseteq\beta,\qquad \forall p\in\operatorname{dom}\beta,\ y(p)<h,$$
--   where $\mathcal A_\square[\mathcal S]$ is the set of producible terminal assemblies and $\alpha\sqsubseteq\beta$ means that $\beta$ agrees with $\alpha$ on every position of $\alpha$.
--
--   This is the first half of the closing argument of Theorem 6.1: once every route to height $h$ is blocked, growth from $\alpha$ stays below $h$ and stops. Theorem 6.1 shows that this setup cannot occur; the statement is one step of that proof by contradiction, and once Theorem 6.1 is proved it holds because its hypotheses are inconsistent.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, p. 36, proof of Theorem 6.1 (mw17.txt lines 1903-1907) and footnote 30 (line 1949); statement plan node TERM1

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **TERM1** (PLAN §3 row TERM1; F r01 §3.10 G6): a producible assembly with no tile at height `h`
that conflicts with every h-successful path has a producible terminal extension with no tile at
height `≥ h`. -/
theorem term1_terminal_extension_low.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    ∃ β : S.State, S.Producible β ∧ S.Terminal β ∧
      Tile.Configuration.IsSubconfiguration α.1 β.1 ∧ ∀ p ∈ β.1.support, p 1 < hHeight m := by sorry

end MW17
