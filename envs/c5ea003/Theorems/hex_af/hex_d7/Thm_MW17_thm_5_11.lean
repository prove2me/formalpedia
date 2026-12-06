-- Prove2me | Theorems.hex_af.hex_d7.Thm_MW17_thm_5_11
-- name    : MW17.thm_5_11
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:21:52.344501+00:00
-- url     : https://prove2.me/theorems/afd7ceb8-d4c4-43ec-99ac-b37a89a6bc12
-- title:
--   Theorem 5.11: each $h$-successful path conflicts with a nowhere-$h$-successful producible path, unless some path leaves the zone
-- statement:
--   Throughout, $\mathcal S=(S,\sigma,1)$ is a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function; write $k=|S|$. Fix an integer $N\ge 20(k+1)$, a scale factor $m\ge 1$ and an $m$-block representation $R$ that reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of the flipped-L system $\mathcal T_N$ (Definition 3.1: a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever). Assume that $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$: the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$, and every producible assembly of $\mathcal S$ maps cleanly under $R$. Write $h=10m$.
--
--   Let $\ell$ be the vertical line $x=k(3m+1)+2m+\tfrac32$. A path $P=P_0P_1\cdots P_{n-1}$ is a sequence of tiles $P_i=(\mathrm{pos}(P_i),\mathrm{type}(P_i))$ with pairwise distinct positions in which consecutive tiles are adjacent and bind; it is **$h$-successful** if it grows from the seed of $\mathcal S$ and its last tile is its only tile at height $y=h$. The glue $\mathrm{glue}(P_iP_{i+1})$ is **visible** if $P_i,P_{i+1}$ lie in one row and no other bond midpoint of $P$ lies on the closed downward vertical ray from $\mathrm{mid}(P_i,P_{i+1})$; it lies in $V_P^+$ (respectively $V_P^-$) if moreover $P_{i+1}$ is east (respectively west) of $P_i$. **$P$'s visible glue on $\ell$** is the bond of $P$ whose midpoint lies on $\ell$ lowest among the bonds of $P$ on $\ell$. Two paths **conflict** if they place different tile types at a common position.
--
--   Let $P$ be an $h$-successful path of $\mathcal S$. Then either some path that grows from the seed of $\mathcal S$ places a tile outside the simulation zone $Z_{m,N}$, or there are
--
--   1. a side $s\in\{+,-\}$ with $P$'s visible glue on $\ell$ in $V_P^s$,
--   2. a pair $(i,j)$ with the properties of Lemma 5.8 for $P$ and $s$,
--   3. an index $k\in\{i,j\}$ and an enclosing branch $D$ for $P$ at $k$ that satisfies Conclusion 2 (i) and (ii) of Lemma 5.10,
--
--   such that the producible nowhere-$h$-successful path $E=P_{0..k}D_{0..|D|-2}$ blocks $P$:
--   $$E\ \text{and}\ P\ \text{conflict.}$$
--
--   The theorem blocks one $h$-successful path at a time: $\sigma\cup\mathrm{asm}(E)$ prevents $P$ from growing to height $h$. The main proof (Section 6) needs one assembly that blocks all $h$-successful paths at once, and builds it from such branches. Theorem 6.1 shows that this setup cannot occur; the statement is one step of that proof by contradiction, and once Theorem 6.1 is proved it holds because its hypotheses are inconsistent.
--
--   **Formalization Note** "$D$ is constructed as in Lemma 5.10" is stated by requiring $D$ to satisfy the conclusions of Lemma 5.10. The first alternative is a producible path leaving the zone; the paper states it as a producible assembly with tiles outside the zone.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, p. 32, Theorem 5.11 (mw17.txt lines 1708-1712); statement plan node BLK1

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Theorem 5.11** (PLAN §3 row BLK1; F r01 §3.8 B2; MW17 L1708-1712): for `P ∈ PU`, either
some path growing from the seed leaves the zone, or a nowhere-h-successful
`E = P_{0..k} D_{0..|D|-2}` built as in Lemma 5.10 conflicts with `P`. -/
theorem thm_5_11.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (P : List (PTile Label)) (hP : HSuccessful S m P) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ (s : Side) (i j : ℕ), VisibleOnEllIn S m P s ∧ Lemma58Pair S m P s i j ∧
      ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
        EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp) (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
        PathsConflict (P.take (k + 1) ++ D.dropLast) P := by sorry

end MW17
