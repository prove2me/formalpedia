-- Prove2me | Theorems.hex_ec.hex_5e.Thm_WeilConjectures_Etale_chartCurveTrace_etaleAug_lift_of_model
-- name    : WeilConjectures.Etale.chartCurveTrace_etaleAug_lift_of_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:38.469131+00:00
-- url     : https://prove2.me/theorems/ec5e6a19-c8ea-55bf-a12b-8ae2d1357834
-- title:
--   The curve trace of a finite model factors through any étale refinement
-- statement:
--   For an algebraically closed field $\Omega$, an open immersion $j:U\to Q$ and a finite $p:Q\to\mathbb P^1_\Omega$ with $p\circ j$ flat and locally of finite presentation, $n$ invertible in $\Omega$ and $\zeta$ a primitive $n$-th root of unity, the curve trace value of $z\in H^2(Q,j_!\mathbb Z/n)$ (Lean `chartCurveTraceValue`) is the image of $z$ under the trace of the finite model $H^2(Q,j_!\mathbb Z/n)\to H^2(\mathbb P^1_\Omega,\mathbb Z/n)$ followed by $H^2(\mathbb P^1_\Omega,\mathbb Z/n)\cong H^2(\mathbb P^1_\Omega,\mu_n)\cong\mathbb Z/n$ (through $\zeta$ and the degree). Let $j:W\to P$, $a:V\to Q$ be open immersions and $p:P\to\mathbb P^1_\Omega$, $r:Q\to\mathbb P^1_\Omega$ finite with $p\circ j$ and $r\circ a$ étale, and $b:V\to U$, $g:U\to W$ étale with $r\circ a=p\circ j\circ g\circ b$. For every $z\in H^2(Q,a_!\mathbb Z/n)$ there is $y\in H^2(P,j_!g_!\mathbb Z/n)$ whose image under $j_!(\mathrm{aug}_g)$ has the same curve trace value for $(j,p)$ as $z$ has for $(a,r)$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_4b.hex_78.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK WeilConjectures.ProjLine

theorem WeilConjectures.Etale.chartCurveTrace_etaleAug_lift_of_model {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {V U W P Q : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ P1 Ω) [IsFinite p] [Etale (j ≫ p)]
    (a : V ⟶ Q) [IsOpenImmersion a] (r : Q ⟶ P1 Ω) [IsFinite r] [Etale (a ≫ r)]
    (b : V ⟶ U) [Etale b] (g : U ⟶ W) [Etale g]
    (h : a ≫ r = (b ≫ g) ≫ (j ≫ p))
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (n : ℕ) [NeZero n] (hn : (n : Ω) ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek a).obj (const V (ZN n))).H 2) :
    ∃ y : ((shriek j).obj ((shriek g).obj (const U (ZN n)))).H 2,
      chartCurveTraceValue j p (P1.π Ω) n hn hζ
        (Sheaf.H.map ((shriek j).map (etaleAug g (ZN n))) 2 y) =
      chartCurveTraceValue a r (P1.π Ω) n hn hζ z := by sorry
