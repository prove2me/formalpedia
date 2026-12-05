-- Prove2me | Theorems.hex_e3.hex_a0.Thm_WeilConjectures_Etale_chartDatum_cover
-- name    : WeilConjectures.Etale.chartDatum_cover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:11:50.879167+00:00
-- url     : https://prove2.me/theorems/e3a01bcb-4090-5768-8c9c-c663f72aa4a2
-- title:
--   Open subsets with chart data cover a smooth scheme
-- statement:
--   Let $K$ be a field, $j:U\to P$, $p:P\to\operatorname{Spec}K$ with $pj$ smooth of relative dimension $d$. Every $x\in U$ lies in the image of an open immersion $\iota:W\to U$ carrying a chart datum.
--   A *chart datum* on an open immersion $\iota:W\to U$ (`ChartDatum K d j p ι`) is a flat, finitely presented, locally quasi-finite chart $u:W\to\mathbb A^d_K$ over $K$ with a finite locally projective model; `chartBaseTrace` is the chart trace $H^{2d}(P,j_!\iota_!\Lambda_\nu)\to\Lambda_\nu$ read in the canonical model $(P,\iota j,p)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 c), pp. 359–360; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.37.21 (tag 054L), p. 83; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.10, p. 141. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.chartDatum_cover (K : Type) [Field K] (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Spec (.of K))
    [SmoothOfRelativeDimension d (j ≫ p)] (x : U) :
    ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ Nonempty (ChartDatum K d j p ι) ∧
      x ∈ Set.range ι.base := by sorry
