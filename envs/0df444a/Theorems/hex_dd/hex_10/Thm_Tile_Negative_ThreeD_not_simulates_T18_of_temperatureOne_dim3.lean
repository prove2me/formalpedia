-- Prove2me | Theorems.hex_dd.hex_10.Thm_Tile_Negative_ThreeD_not_simulates_T18_of_temperatureOne_dim3
-- name    : Tile.Negative.ThreeD.not_simulates_T18_of_temperatureOne_dim3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:27.106966+00:00
-- url     : https://prove2.me/theorems/dd10aee9-c023-4e01-860f-063132954935
-- title:
--   No three-dimensional temperature-1 system simulates $\mathcal T_{18}$ (3D half of Theorem 1.6, repaired clean mapping)
-- statement:
--   Throughout, a $d$-dimensional aTAM system $\mathcal S$ over a glue-label type $\Lambda$ (a type with decidable equality) consists of a glue strength function on $\Lambda$, a finite set of tile types (each face carries a glue of $\Lambda$ or is blank), a finite stable seed assembly $\sigma$ built from these tiles, and a temperature $\tau\ge1$. The producible assemblies $\mathcal A[\mathcal S]$ are those reached from $\sigma$ by a finite assembly sequence or by an infinite one (whose result is the union of its stages); $\mathcal A_\Box[\mathcal S]$ denotes the terminal ones.
--
--   $\mathcal T_{18}$ is the two-dimensional temperature-2 system of Figure 4: 18 tile types over the 16 glue labels $g_1,\dots,g_{16}$, where $g_{11}$ and $g_{14}$ have strength 1 and all other glues strength 2, with a single seed tile at the origin. Two one-tile-wide arms grow from the seed to nondeterministically chosen lengths, each arm grows a finger, and only if the two arms have equal length does the keystone attach cooperatively (by its two strength-1 glues), followed by the flagpole and the flag.
--
--   For a target $\mathcal T$ of dimension $d$, a simulator $\mathcal S$ of dimension $d'$, a scale $m\in\mathbb Z^+$ and a slice embedding $e:\mathbb Z^d\to\mathbb Z^{d'}$ (an additive map with an additive left inverse, the projection), a valid $m$-block representation $R$ is a partial map from contents of $m$-blocks of $\mathcal S$-tiles to $\mathcal T$-tile types that is monotone: if a block content is decoded to $t$, every extension of that content is decoded to $t$. The represented configuration $R^*(\alpha')$ has at target cell $q$ the decoding of the simulator macroblock at $e(q)$. "$\mathcal S$ simulates $\mathcal T$ under $R$" is Definition 2.4: equivalent productions (Definition 2.1: $R^*$ maps $\mathcal A[\mathcal S]$ onto $\mathcal A[\mathcal T]$ and $\mathcal A_\Box[\mathcal S]$ onto $\mathcal A_\Box[\mathcal T]$, and every $\alpha'\in\mathcal A[\mathcal S]$ maps cleanly to $R^*(\alpha')$), $\mathcal T$ follows $\mathcal S$ (Definition 2.2), and $\mathcal S$ models $\mathcal T$ (Definition 2.3, over all finite and infinite target productions). Here the target plane is the macroblock plane $z=0$ of the three-dimensional simulator, $e(x,y)=(x,y,0)$ with projection $(x,y,z)\mapsto(x,y)$. Clean mapping follows the repaired convention P4 of the formalization's errata: either every occupied $m$-block of $\alpha'$ is the origin block, or every occupied macroblock $p\in\mathbb Z^3$ equals or is face-adjacent, in the simulator macrogrid, to $e(q)$ for some cell $q$ occupied in $R^*(\alpha')$. The printed formula (p. 11) is ill-typed when $d=d'-1$, and read literally by zeroing the third coordinate it bounds no macro-height; the repair allows fuzz in the two blocks directly above and below a represented block and nowhere at height $|z|\ge2$ (apart from the origin case). The three-dimensional statement is asserted for this reading only.
--
--   Let $\Lambda$ be a label type with decidable equality, $\mathcal S$ a three-dimensional aTAM system over $\Lambda$ with temperature $1$, $m\in\mathbb Z^+$, and $R$ any valid $m$-block representation from three-dimensional $\mathcal S$-tile types to two-dimensional $\mathcal T_{18}$-tile types. Then
--
--   $$\neg\bigl(\mathcal S\ \text{simulates}\ \mathcal T_{18}\ \text{under}\ R\ \text{through}\ e(x,y)=(x,y,0)\bigr).$$
--
--   This is the three-dimensional half of Theorem 1.6 and the geometric core of Theorem 1.2. Only the simulator gains a dimension; the target remains the planar system $\mathcal T_{18}$.
--
--   **Formalization Note** No planarity, flatness, off-slice emptiness or macro-height hypothesis is placed on the simulator; height control comes only from the repaired clean-mapping clause P4 described above. $\Lambda$ may lie in any universe and need not be finite.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 5, Theorem 1.6 (three-dimensional simulators), lines 20-24 of p. 5, with footnote 1, lines 42-44 of p. 5; p. 4, Theorem 1.2, lines 13-14 of p. 4 ("the same proof from Section 3 also works in 3D"); the system T of Section 3.3 and Figure 4, p. 18 lines 1-7 and 27-35; definitions used: clean mapping p. 11 lines 16-31, Definitions 2.1-2.3 p. 11 line 37 to p. 12 line 4, Definition 2.4 p. 12 lines 9-10; SODA proceedings Theorem 1.5 (p. 754); clean mapping read by erratum P4 (proceedings p. 757, long edition p. 11); Lean: tile 142ce52f3, Tile/Negative/ThreeD/Capstone.lean:206.

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_ec.hex_18.Def_Tile_Simulation_Dynamics
import Definitions.hex_55.hex_90.Def_Tile_Witness_T18_Table
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

theorem not_simulates_T18_of_temperatureOne_dim3
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (htemperature : S.TemperatureOne) :
    ¬Tile.Simulation.Simulates R Blocks.SliceEmbedding.plane2In3 S
      Witness.T18.system := by sorry

end ThreeD

end Negative

end Tile
