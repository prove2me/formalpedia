-- Prove2me | Theorems.hex_85.hex_d5.Thm_MW17_thm_6_1
-- name    : MW17.thm_6_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:24:16.346439+00:00
-- url     : https://prove2.me/theorems/85d50d15-cade-40ba-a360-5d3dae856424
-- title:
--   Theorem 6.1 (fixed-target form): no planar temperature-1 system has equivalent productions with $\mathcal T_N$ when $N\ge 20(|S|+1)$
-- statement:
--   Let $\mathcal S=(S,\sigma,1)$ be a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function, and let $k=|S|$. For $N\ge 0$ let $\mathcal T_N$ be the flipped-L system (Definition 3.1): a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever. For a scale factor $m\ge1$, an $m$-block representation $R$ reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of $\mathcal T_N$; $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$ if the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$ and every producible assembly of $\mathcal S$ maps cleanly under $R$.
--
--   Then for every $N\ge 20(k+1)$, every scale factor $m\ge1$ and every $m$-block representation $R$,
--   $$\neg\ \big(\mathcal S \text{ and } \mathcal T_N \text{ have equivalent productions under } R\big).$$
--
--   This is the combinatorial core of the paper: a fixed planar temperature-1 tile set cannot reproduce, at any scale, the productions of the flipped-L systems with long arms. Theorem 1.1 follows by choosing such a target for a given platform.
--
--   **Formalization Note** The printed theorem quantifies $N$ after $U,m,\sigma,R_m$ and compares only shapes; with the representation fixed the left-hand set does not depend on $N$ while the shapes of $\mathcal T_N$ do, so the printed form holds for a trivial reason. The statement here fixes the target first and asks for equivalent productions, which include the clean mapping that the proof uses. The threshold is $N\ge 20(k+1)$ (printed: $N\ge 10|U|$), the value recorded with the corrected line $\ell$ of Lemma 5.8; any threshold that depends only on $k$ suffices for Theorem 1.1.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, p. 33, Theorem 6.1 (mw17.txt lines 1765-1768), proof pp. 34-37; statement plan node CAP-A (fixed-target form, repairs SEED and E3)

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Theorem 6.1, fixed-target form** (plan node CAP-A, PLAN §1.2 lines 456-474, F's
`FlippedL.not_equivalentProductions`).  For every planar temperature-1 system `S`, every
`N ≥ 20(|S.tileSet| + 1)`, every scale `m` and every valid `m`-block representation `R`, `S`
does not have equivalent productions with the flipped-L system `T_N` under `R`. -/
theorem thm_6_1.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))) :
    ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N) := by sorry

end MW17
