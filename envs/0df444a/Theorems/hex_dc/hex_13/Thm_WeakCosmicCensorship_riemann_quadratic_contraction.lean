-- Prove2me | Theorems.hex_dc.hex_13.Thm_WeakCosmicCensorship_riemann_quadratic_contraction
-- name    : WeakCosmicCensorship.riemann_quadratic_contraction
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T18:50:36.925188+00:00
-- url     : https://prove2.me/theorems/dc1381da-e880-5698-b082-bf2615f5e4d8
-- title:
--   The quadratic half of the pulled-back Riemann tensor
-- statement:
--   In the same notation, the quadratic part of the contracted ambient Riemann tensor, $\sum_{A,B,C,D,e} g_{Ae}\bigl(\sum_f\Gamma^{e}{}_{Cf}\Gamma^{f}{}_{DB}-\sum_f\Gamma^{e}{}_{Df}\Gamma^{f}{}_{CB}\bigr)J^A{}_aJ^B{}_bJ^C{}_cJ^D{}_d$, equals $\sum_{A,E} g_{AE}J^A{}_a\bigl(\sum_F (W_c)^{E}{}_F(D_d\partial_b\iota^F-\partial_d\partial_b\iota^F)-\sum_F (W_d)^{E}{}_F(D_c\partial_b\iota^F-\partial_c\partial_b\iota^F)\bigr)$, where $W_c$ is the connection matrix $(W_c)^{F}{}_A=\sum_E\Gamma^{F}{}_{EA}J^E{}_c$ and $D$ is the covariant derivative of the Jacobian along the slice. The two Christoffel products therefore combine with the slice derivatives into the commutator of the connection matrices acting on the Jacobian.
-- source:
--   R. M. Wald, *General Relativity* (1984), ch. 3; S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, ch. VII.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
import Definitions.hex_b4.hex_23.Def_wcc_connD
import Definitions.hex_52.hex_8a.Def_wcc_Wmat
open Set Filter Topology StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem riemann_quadratic_contraction {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        ((∑ f : Fin 4,
            christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
          (∑ f : Fin 4,
            christoffel g e D f (ι x) * christoffel g f C B (ι x))))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ F : Fin 4,
                Wmat g ι c x E F *
                  (connD g ι d b F x -
                    pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by sorry

end WeakCosmicCensorship
