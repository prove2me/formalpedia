-- Prove2me | Theorems.hex_f1.hex_d7.Thm_MildHamilton_Main_bip_cutdense_of_norm
-- name    : MildHamilton.Main.bip_cutdense_of_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:35.795064+00:00
-- url     : https://prove2.me/theorems/f1d7c42a-167e-5f7f-bca9-6a3df037e3ed
-- title:
--   Cut density of $G[X,Y]$ from minimum degree and $\|A[X,Y]-cJ\|$
-- statement:
--   Let $X,Y$ be disjoint finite vertex sets of a graph $G$, let $c\ge0$, and suppose that every vertex of $X$ has at least $\delta_{\min}$ neighbours in $Y$, every vertex of $Y$ has at least $\delta_{\min}$ neighbours in $X$, and
--   $$\bigl\|A[X,Y]-cJ\bigr\|\le\beta .$$
--   Then the bipartite graph $G[X,Y]$ is $\dfrac{\delta_{\min}-\beta}{|X\cup Y|}$-cut-dense on $X\cup Y$, that is,
--   $$e_{G[X,Y]}(S,(X\cup Y)\setminus S)\ \ge\ \frac{\delta_{\min}-\beta}{|X\cup Y|}\,|S|\,|(X\cup Y)\setminus S|\qquad(S\subseteq X\cup Y).$$
--
--   This is the bipartite version of Lemma 2.1 (spectral gap gives cut density) in the form used in the proof of Theorem 1.3 (p. 12), where it is applied to random pairs of layers after Lemma 2.2. It follows from the quadratic form of the Laplacian evaluated at the centred indicator vector of $S$.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Lemma 2.1 (p. 3) as applied in Lemma 4.7 (p. 10) and Part 1 of the proof of Theorem 1.3 (p. 12)

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

namespace MildHamilton.Main

/-- Cut density of a bipartite graph from a minimum degree and an operator-norm bound on its centred
biadjacency matrix: if every vertex of `X` has at least `δmin` neighbours in `Y` and vice versa, and
`‖A[X, Y] − c J‖ ≤ β` for some `c ≥ 0`, then `G[X, Y]` is `(δmin − β)/|X ∪ Y|`-cut-dense on `X ∪ Y`. -/
theorem bip_cutdense_of_norm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (hXY : Disjoint X Y) (c δmin β : ℝ) (hc : 0 ≤ c)
    (hdegX : ∀ v ∈ X, δmin ≤ (nbrCount G v Y : ℝ)) (hdegY : ∀ v ∈ Y, δmin ≤ (nbrCount G v X : ℝ))
    (hnorm : opNorm (centeredBiadj G c X Y) ≤ β) :
    CutDenseOn (bipGraph G X Y) (X ∪ Y) ((δmin - β) / ((X ∪ Y).card : ℝ)) := by sorry

end MildHamilton.Main
