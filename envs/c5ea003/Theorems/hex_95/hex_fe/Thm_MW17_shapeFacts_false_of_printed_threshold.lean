-- Prove2me | Theorems.hex_95.hex_fe.Thm_MW17_shapeFacts_false_of_printed_threshold
-- name    : MW17.shapeFacts_false_of_printed_threshold
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:27:33.080261+00:00
-- url     : https://prove2.me/theorems/95fe3b10-6fb4-4641-862d-f9176871de8c
-- title:
--   Core of Theorem 6.1 at the printed constant: the three shape facts are contradictory for $N\ge 10|U|$
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, $\mathcal S$ is a planar aTAM system with tile set $U$, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation of $\mathcal S$-configurations as $\mathcal T_N$-tiles. Let $\mathcal S$ be a temperature-1 system and $N\ge 10\,|U|$. Then `ShapeFacts S N m` is impossible:
--
--   $$\neg\bigl(\text{(Z)}\wedge\text{(Seed)}\wedge\text{(T)}\bigr),$$
--
--   where (Z) every tile of every producible assembly of $\mathcal S$ lies in the simulation zone, (Seed) every seed tile lies in the cage $[-m,2m)^2$, and (T) every producible terminal assembly occupies target block $(N+1,10)$.
--
--   This is the core of Theorem 6.1 at the printed constant $10|U|$. The printed proof needs the estimate $2|U|(3m+1)+2m+3<Nm$ (footnote 15, p. 23), which fails at $N=10|U|$ for small $|U|$ and $m$ once the seed is caged. The repaired argument samples a window of $3|U|m+1$ columns, for which $|U|(6m+1)+2m+3<Nm$ suffices and holds at $N\ge 10|U|$ whenever $|U|\ge2$; a one-type system is excluded directly from the three facts by a finite west/south replay argument.
--
--   **Formalization Note** The wider threshold $N\ge 20(|U|+1)$ is the separate node `MW17.Final.shapeFacts_false_of_wide_threshold`.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 6.1 (p. 33) at the printed constant 10|U|, with Lemma 5.8 and footnote 15 (p. 23) repaired; tile 142ce52f3, Tile/MW17/CapA_Thm61.lean, Tile/MW17/Thm_MW17_ten.lean, Tile/MW17/Lemmas/Thm61Core.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

universe v

/-- The printed threshold supplies the common core. The singleton case uses
finite west/south replay; every larger inventory uses short clearance. -/
theorem shapeFacts_false_of_printed_threshold {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (hshape : ShapeFacts S N m) : False := by sorry

end MW17
