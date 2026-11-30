-- Prove2me | Theorems.hex_f3.hex_bc.Thm_BourgainUnion_Euclidean_Route_one_set_extension
-- name    : BourgainUnion.Euclidean.Route.one_set_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:41.960592+00:00
-- url     : https://prove2.me/theorems/f3bc24e7-45dc-4543-a6db-2a121f3e1e0d
-- title:
--   Adding one Euclidean set with factors $t$ and $s$ (Lemmas 4.6–4.7, condition (15))
-- statement:
--   Let $X$ be a finite pseudometric space and let $t,s\ge1$ satisfy $s^2\ge2$ and
--   $$(t^2-1)(s^2-2)\ge\frac\pi2 .$$
--   Let $B\subseteq Y\subseteq X$ with $Y\setminus B\neq\emptyset$ and $B$ Euclidean. Then every map $f$ that is $1$-Lipschitz on $Y\setminus B$ has an extension $F$ (agreeing with $f$ on $Y\setminus B$) with values on $Y$ in $\operatorname{conv}f(Y\setminus B)$ such that
--   $$\|F(b)-F(b')\|\le t\,d(b,b'),\qquad \|F(a)-F(b)\|\le s\,d(a,b)\qquad(a\in Y\setminus B,\ b,b'\in B).$$
--
--   This is the content of Lemma 4.7 applied with the energy bound (9) of Lemma 4.6, under condition (15) of Section 4.6: $\sqrt{2\pi IJ}\le(t^2-1)I+(s^2-2)J$. It is the property `PermitsExtensions` for the class of Euclidean added sets, used in Lemma 4.8 and in Appendix B.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Lemma 4.7, p. 19; Section 4.6, condition (15), p. 20

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Definitions.hex_25.hex_8e.Def_BourgainUnion_Euclidean_AveragingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- Lemmas 4.6 and 4.7 combined: adding one Euclidean set admits extensions with factor `t`
inside the set and `s` across it, whenever `(t^2-1)(s^2-2) ≥ π/2` (inequality (15)). -/
theorem one_set_extension {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hs2 : 2 ≤ s ^ 2)
    (hts : Real.pi / 2 ≤ (t ^ 2 - 1) * (s ^ 2 - 2)) :
    PermitsExtensions (X := X) (fun _ B => IsEuclidean B) t s := by sorry

end BourgainUnion.Euclidean.Route
