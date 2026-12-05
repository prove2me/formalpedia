-- Prove2me | Theorems.hex_ec.hex_66.Thm_WeilConjectures_Etale_Torsor_delta_eq_zero_iff
-- name    : WeilConjectures.Etale.Torsor.delta_eq_zero_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:47:52.013367+00:00
-- url     : https://prove2.me/theorems/ec66c1f3-7a01-5719-8362-019834125f07
-- title:
--   The connecting class of a section vanishes iff the section lifts
-- statement:
--   On a site with Ext groups for abelian sheaves (universe $u$), for a short exact sequence $0\to S_1\to S_2\to S_3\to0$ and $s\in S_3(T)$, the connecting class $\delta(s)\in\operatorname{Ext}^1(\mathbb Z[T],S_1)$ is zero iff $s$ is the image of a section of $S_2$ over $T$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ): isomorphism classes of $H$-torsors correspond to $H^1(\mathcal C,H)$, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_76.hex_19.Def_WeilConjectures_Etale_TorsorBasic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Torsor
open CategoryTheory CategoryTheory.Limits Opposite Abelian
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

theorem WeilConjectures.Etale.Torsor.delta_eq_zero_iff {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) {T : C}
    (s : ToType (S.X₃.obj.obj (op T))) :
    delta J hS s = 0 ↔ ∃ x : ToType (S.X₂.obj.obj (op T)), S.g.hom.app (op T) x = s := by sorry
