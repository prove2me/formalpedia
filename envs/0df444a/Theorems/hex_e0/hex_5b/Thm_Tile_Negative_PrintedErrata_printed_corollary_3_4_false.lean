-- Prove2me | Theorems.hex_e0.hex_5b.Thm_Tile_Negative_PrintedErrata_printed_corollary_3_4_false
-- name    : Tile.Negative.PrintedErrata.printed_corollary_3_4_false
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:59:26.153952+00:00
-- url     : https://prove2.me/theorems/e05b3215-a173-4d0c-9589-5a5c4d2cc6e5
-- title:
--   Erratum: Corollary 3.4 (bond-forming submovies) as printed is false
-- statement:
--   Fix a $d$-dimensional aTAM system $\mathcal S$ over a label type $\Lambda$ (arbitrary universe, decidable equality) with seed $\sigma$. A history $\vec\alpha$ of $\mathcal S$ is either a finite placement run from the seed (a list of tile placements, each attachable at its moment, ending in a state $\alpha$) or a strict infinite run from the seed (one tile placed at every step $n\in\mathbb N$); its result $\alpha$ is the final assembly or the union of all stages, respectively. A window $w$ is a total two-colouring $w:\mathbb Z^d\to\{\mathrm{false},\mathrm{true}\}$ of the cells, its boundary is the set of unit faces whose two cells get different colours, and its translate by $\vec c\in\mathbb Z^d$ is $(w+\vec c)(p)=w(p-\vec c)$. The false shore of $w$ is the side intended to contain the seed. The window movie $M_{\vec\alpha,w}$ lists, in placement order, one batch for every placement that exposes a nonblank glue on a boundary face of $w$; a batch records the position and the events (position, direction, glue label) of all such faces of that tile.
--
--   The bond-forming submovie of a history keeps from each batch of its window movie only the events whose face carries a positive-strength bond in the final result $\alpha$, with the event's tile exposing the recorded glue there, and drops batches left empty. For a finite or infinite history, the bond-forming submovies of its finite stages (the first $n$ placements, each filtered against the complete result) are compared by their finite prefixes: the submovies of $\vec\alpha$ in $w$ and of $\vec\beta$ in $w+\vec c$ agree up to $\vec c$ when, for every finite list $L$ of batches, $L$ is a prefix of the stage submovie of $\vec\alpha$ for some stage if and only if $L+\vec c$ is a prefix of the stage submovie of $\vec\beta$ for some stage. For two finite histories this is equality after translation. This literal relation records no time-zero seed glues.
--
--   Write $\mathrm{C}_{3.4}$ for the literal printed corollary, stated for label types in the lowest universe: for every dimension $d$, every label type $\Lambda$ with decidable equality, every $d$-dimensional aTAM system $\mathcal S$ over $\Lambda$, every window $w$, every $\vec c\in\mathbb Z^d$ and every two finite-or-infinite histories $\vec\alpha,\vec\beta$ of $\mathcal S$ with results $\alpha,\beta$, if
--
--   1. the seed of $\mathcal S$ lies on the false shore of $w$,
--   2. the seed lies on the false shore of $w+\vec c$, and
--   3. the bond-forming submovies of $\vec\alpha$ in $w$ and of $\vec\beta$ in $w+\vec c$ agree up to $\vec c$,
--
--   then the assembly $\alpha_L\cup(\beta_R-\vec c)$ is producible and the assembly $(\beta_L-\vec c)\cup\alpha_R$ is producible, both in the frame of $\alpha$; explicitly the second one is $p\mapsto\alpha(p)$ for $w(p)=\mathrm{true}$ and $p\mapsto\beta(p+\vec c)$ for $w(p)=\mathrm{false}$. The theorem is
--
--   $$\neg\,\mathrm{C}_{3.4}.$$
--
--   Corollary 3.4 states that Lemma 3.3 remains valid when the window movies are replaced by their bond-forming submovies. Its second conclusion inherits the translated seed of Lemma 3.3 (2): a one-tile terminal system whose only tile is blank, with the seed history used twice, satisfies all three hypotheses with empty submovies, yet translating the seed-side component moves the anchored seed tile, so the second assembly is not producible. The repaired corollary, with the second hybrid kept in the frame of $\beta$ and the time-zero seed glues recorded, is the node `Tile.Movies.seededBondWindowMovieLemma`.
--
--   **Formalization Note** The shore hypotheses encode the printed requirement that $\alpha_L$ and $\beta_L$ are the parts containing the seed. The first conclusion is kept as printed; only the conjunction of the two conclusions is refuted.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 17, Corollary 3.4, lines 33-38 of p. 17, refuted as printed; with Lemma 3.3, p. 15 lines 12-26; definitions used: Definition 3.1 and window translation p. 14 lines 9-18, Definition 3.2 (window movie) p. 14 lines 30-37; bond-forming submovie p. 17 lines 26-31; SODA proceedings number of the corollary not recorded in our sources (the proceedings Window Movie Lemma is Lemma 3.1, p. 759); errata P6; Lean: tile 142ce52f3, Tile/Negative/PrintedErrata.lean:162 (statement PrintedCorollaryThreeFour at line 67).

import Definitions.hex_d0.hex_3b.Def_Tile_Negative_PrintedErrata
import Mathlib.Tactic
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile

namespace Negative

namespace PrintedErrata

open ATAM

open Simulation

open Movies

open Movies.Counterexamples

noncomputable section

universe u

theorem printed_corollary_3_4_false :
    ¬ PrintedCorollaryThreeFour.{0} := by sorry

end

end PrintedErrata

end Negative

end Tile
