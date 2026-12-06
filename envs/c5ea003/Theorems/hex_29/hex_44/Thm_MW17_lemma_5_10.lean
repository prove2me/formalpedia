-- Prove2me | Theorems.hex_29.hex_44.Thm_MW17_lemma_5_10
-- name    : MW17.lemma_5_10
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:21:13.567043+00:00
-- url     : https://prove2.me/theorems/2944fb3f-337f-41c0-935a-331b1a329e37
-- title:
--   Lemma 5.10 (with endpoint repair): an $h$-successful path can be pumped out of the zone or has a nowhere-$h$-successful enclosing branch
-- statement:
--   Throughout, $\mathcal S=(S,\sigma,1)$ is a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function; write $k=|S|$. Fix an integer $N\ge 20(k+1)$, a scale factor $m\ge 1$ and an $m$-block representation $R$ that reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of the flipped-L system $\mathcal T_N$ (Definition 3.1: a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever). Assume that $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$: the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$, and every producible assembly of $\mathcal S$ maps cleanly under $R$. Write $h=10m$.
--
--   Let $\ell$ be the vertical line $x=k(3m+1)+2m+\tfrac32$. A path $P=P_0P_1\cdots P_{n-1}$ is a sequence of tiles $P_i=(\mathrm{pos}(P_i),\mathrm{type}(P_i))$ with pairwise distinct positions in which consecutive tiles are adjacent and bind; it is **$h$-successful** if it grows from the seed of $\mathcal S$ and its last tile is its only tile at height $y=h$. The glue $\mathrm{glue}(P_iP_{i+1})$ is **visible** if $P_i,P_{i+1}$ lie in one row and no other bond midpoint of $P$ lies on the closed downward vertical ray from $\mathrm{mid}(P_i,P_{i+1})$; it lies in $V_P^+$ (respectively $V_P^-$) if moreover $P_{i+1}$ is east (respectively west) of $P_i$. **$P$'s visible glue on $\ell$** is the bond of $P$ whose midpoint lies on $\ell$ lowest among the bonds of $P$ on $\ell$. Enclosing branches and right or left turns from a path are as in the definition item (Definition 5.9 and Section 2.3 of the source).
--
--   Let $P$ be an $h$-successful path of $\mathcal S$, let $s\in\{+,-\}$ be such that $P$'s visible glue on $\ell$ lies in $V_P^s$, and let $(i,j)$ be any pair of indices with the properties of Lemma 5.8 for $P$ and $s$. Then at least one of the following holds:
--
--   1. some path that grows from the seed of $\mathcal S$ places a tile outside the simulation zone $Z_{m,N}$;
--   2. for some $k\in\{i,j\}$ there is an enclosing branch $D$ for $P$ at $k$ such that, with $E=P_{0..k}D_{0..|D|-2}$:
--      - (i) $E$ is nowhere-$h$-successful and has the same visible glue on $\ell$ as $P$;
--      - (ii) for every $a\le |D|-2$ and every path $R$ such that $Q=P_{0..k}D_{0..a}R$ is $h$-successful and turns right (if $s=+$) or left (if $s=-$) from $P_{0..k}D$, either $\mathrm{glue}(P_kD_0)$ is not visible relative to $Q$, or $Q$ has a visible glue on $\ell$ strictly lower than $P$'s visible glue on $\ell$.
--
--   In short,
--   $$\big(\exists\ \text{producible path leaving } Z_{m,N}\big)\ \vee\ \big(\exists\,k\in\{i,j\}\ \exists\,D\ \text{enclosing branch for } P \text{ at } k \text{ with (i) and (ii)}\big).$$
--
--   This is the paper's first main tool: it either pumps $P$ out of the zone, which contradicts the simulation, or produces a branch that encloses $P$ while consuming no visible glue of $\ell$ that later paths could use. Theorem 5.11 turns the branch into a block for $P$, and Section 6 combines such branches for all $h$-successful paths. Theorem 6.1 shows that this setup cannot occur; the statement is one step of that proof by contradiction, and once Theorem 6.1 is proved it holds because its hypotheses are inconsistent.
--
--   **Formalization Note** The turn in (ii) is measured against the whole grown reference $P_{0..k}D$, including the last tile of $D$; the printed text uses $P_{0..k}D_{0..|D|-2}$, which leaves no reference direction at the last kept tile. "A lower visible glue on $\ell$" is read for the whole candidate $Q$. The statement holds for every Lemma 5.8 pair $(i,j)$, which is stronger than the paper's "$i,j$ as in Lemma 5.8". The certificate data of the proof's case analysis are not part of the statement.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, pp. 25-26, Lemma 5.10 (mw17.txt lines 1309-1329), with Definition 5.9 (p. 24, lines 1245-1252); statement plan nodes B0, B.W_cc and EC (repair ENDPT)

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Lemma 5.10 with the endpoint clause** (plan nodes B0, B.W_cc and EC, repair ENDPT; F r01 §3.8;
MW17 L1309-1329).  For `P ∈ PU` and any `(i, j, s)` satisfying `Lemma58Pair` (this quantifies over
every pair with the Lemma 5.8 properties, stronger than the paper's "i, j as in Lemma 5.8"): (1) some
path growing from the seed has a tile outside the zone, or (2) for some `k ∈ {i, j}` there is an
enclosing branch `D` with `E = P_{0..k} D_{0..|D|-2}` nowhere-h-successful, with the same visible glue
on `ℓ` as `P`, and every h-successful `P_{0..k} D_{0..a} R` (`a ≤ |D|-2`) that turns `s`-wards from
the whole grown reference `P_{0..k} D` (the excluded tile `D_{|D|-1}` included, repair EC) hides
`glue(P_k D_0)` or itself has a lower visible glue on `ℓ` than `P`.  The leaf-tagged P1-P9 data of
B.W_cc are not part of the statement. -/
theorem lemma_5_10.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp) (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) := by sorry

end MW17
