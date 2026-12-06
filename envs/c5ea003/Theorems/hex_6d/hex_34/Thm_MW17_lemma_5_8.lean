-- Prove2me | Theorems.hex_6d.hex_34.Thm_MW17_lemma_5_8
-- name    : MW17.lemma_5_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:20:39.247207+00:00
-- url     : https://prove2.me/theorems/6d349773-bd69-40bf-b9a7-ff6d7ad161ac
-- title:
--   Lemma 5.8 (repaired): two equal visible glues of one side beyond $\ell$, at least $3m$ apart horizontally and at most $3m$ apart vertically
-- statement:
--   Throughout, $\mathcal S=(S,\sigma,1)$ is a two-dimensional tile assembly system at temperature $1$, with finite tile set $S$, seed $\sigma$ and an arbitrary glue strength function; write $k=|S|$. Fix an integer $N\ge 20(k+1)$, a scale factor $m\ge 1$ and an $m$-block representation $R$ that reads $m\times m$ blocks of $\mathcal S$-assemblies as tile types of the flipped-L system $\mathcal T_N$ (Definition 3.1: a seed tile at the origin, a row growing $N+1$ steps east, then a column growing north forever). Assume that $\mathcal S$ and $\mathcal T_N$ have **equivalent productions** under $R$: the $R^*$-images of the producible (respectively terminal) assemblies of $\mathcal S$ are exactly the producible (respectively terminal) assemblies of $\mathcal T_N$, and every producible assembly of $\mathcal S$ maps cleanly under $R$. Write $h=10m$.
--
--   Let $\ell$ be the vertical line $x=k(3m+1)+2m+\tfrac32$. A path $P=P_0P_1\cdots P_{n-1}$ is a sequence of tiles $P_i=(\mathrm{pos}(P_i),\mathrm{type}(P_i))$ with pairwise distinct positions in which consecutive tiles are adjacent and bind; it is **$h$-successful** if it grows from the seed of $\mathcal S$ and its last tile is its only tile at height $y=h$. The glue $\mathrm{glue}(P_iP_{i+1})$ is **visible** if $P_i,P_{i+1}$ lie in one row and no other bond midpoint of $P$ lies on the closed downward vertical ray from $\mathrm{mid}(P_i,P_{i+1})$; it lies in $V_P^+$ (respectively $V_P^-$) if moreover $P_{i+1}$ is east (respectively west) of $P_i$. **$P$'s visible glue on $\ell$** is the bond of $P$ whose midpoint lies on $\ell$ lowest among the bonds of $P$ on $\ell$.
--
--   Let $P$ be an $h$-successful path of $\mathcal S$ and let $s\in\{+,-\}$ be such that $P$'s visible glue on $\ell$ lies in $V_P^s$; put $\varepsilon=+1$ if $s=+$ and $\varepsilon=-1$ if $s=-$. Then there are indices
--   $$i<j\quad\text{with}\quad \varepsilon\,(x(P_i)-\ell)>0,\qquad \varepsilon\,(x(P_j)-x(P_i))\ge 3m,\qquad |y(P_j)-y(P_i)|\le 3m,$$
--   and moreover:
--
--   1. every index $v$ of $P$'s visible glue on $\ell$ satisfies $v<i$;
--   2. $\mathrm{glue}(P_jP_{j+1})$ exists, and both $\mathrm{glue}(P_iP_{i+1})$ and $\mathrm{glue}(P_jP_{j+1})$ lie in $V_P^s$;
--   3. the glue on the output side of $P_i$ equals the glue on the output side of $P_j$.
--
--   The pair $(i,j)$ is the pumping window of Lemma 5.10: the segment of $P$ from $P_i$ to $P_j$ starts and ends with the same visible glue type and travels at least $3m$ horizontally, so repeating it would carry $P$ out of the zone unless something blocks it. Theorem 6.1 shows that this setup cannot occur; the statement is one step of that proof by contradiction, and once Theorem 6.1 is proved it holds because its hypotheses are inconsistent.
--
--   **Formalization Note** Relative to the printed lemma, $\ell$ is moved $m$ to the right (the simulator seed is only known to lie in the five blocks around the origin), the pair is required to follow $P$'s visible glue on $\ell$ (condition 1), and visible glues are horizontal bonds.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, p. 23, Lemma 5.8 (mw17.txt lines 1196-1206); statement plan node REP (repairs SEED, E2, REP)

import Definitions.hex_e1.hex_e8.Def_MW17_defs

namespace MW17

/-- **Lemma 5.8, repaired** (PLAN §3 row REP; F r01 §3.7; MW17 L1196-1206): for an
h-successful path whose visible glue on `ℓ` (abscissa `|S|(3m+1) + 2m + 3/2`) is in `V^s_P`,
there are `v < i < j` with the properties recorded in `Lemma58Pair`. -/
theorem lemma_5_8.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j := by sorry

end MW17
