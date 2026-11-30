-- Prove2me | Theorems.hex_e2.hex_00.Thm_ForgetAlt_Postdom_cl_cl
-- name    : ForgetAlt.Postdom.cl_cl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:03:51.044081+00:00
-- url     : https://prove2.me/theorems/e2004eb1-eb0a-5fb7-b9c8-205904c6d949
-- title:
--   Class roots are their own last postdominators
-- statement:
--   Let $K$ be a finite DAG. For every vertex $x$,
--
--   $$\mathrm{cl}_K(\mathrm{cl}_K(x)) = \mathrm{cl}_K(x).$$
--
--   That is, the root $r=\mathrm{cl}_K(x)$ of the postdominator class of $x$ satisfies $\mathrm{cl}_K(r)=r$, so it belongs to the class $C_K(r)$ it names. This is implicit in the paper's definition of postdominator classes (p.16).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1676.pdf, Section 3.1.2, printed p.16 (PDF p.17)

import Mathlib
import Definitions.hex_ed.hex_91.Def_ForgetAlt_Postdom

namespace ForgetAlt.Postdom

theorem cl_cl {W : Type} [Finite W] (adj : W → W → Prop)
    (hac : ∀ a, ¬ Relation.TransGen adj a a) (x : W) :
    ForgetAlt.cl adj (ForgetAlt.cl adj x) = ForgetAlt.cl adj x := by sorry

end ForgetAlt.Postdom
