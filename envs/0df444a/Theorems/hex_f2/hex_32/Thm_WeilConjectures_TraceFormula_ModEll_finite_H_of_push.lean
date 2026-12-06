-- Prove2me | Theorems.hex_f2.hex_32.Thm_WeilConjectures_TraceFormula_ModEll_finite_H_of_push
-- name    : WeilConjectures.TraceFormula.ModEll.finite_H_of_push
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:44:16.788841+00:00
-- url     : https://prove2.me/theorems/f2320e47-8709-5d10-994f-5daadcec56dc
-- title:
--   Finiteness of étale cohomology via the Leray spectral sequence
-- statement:
--   Let $f:Y\to X$ be a morphism of schemes, $F$ an abelian sheaf on the small étale site of $Y$ and $B\ge 0$. If $R^bf_*F=0$ for all $b>B$ and $H^a(X,R^bf_*F)$ is finite for all $a,b\ge 0$, then $H^q(Y,F)$ is finite for every $q\ge 0$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XIV, 1.9; The Stacks Project, Étale Cohomology, Proposition 59.54.2 (Tag 03QC). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange

set_option autoImplicit false
open WeilConjectures.TraceFormula.ModEll
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

theorem WeilConjectures.TraceFormula.ModEll.finite_H_of_push {X Y : Scheme.{0}} (f : Y ⟶ X) (F : SmallEtaleAbelianSheaf Y) (B : ℕ)
    (hz : ∀ b : ℕ, B < b → IsZero ((higherDirectImage f b).obj F))
    (hfin : ∀ b a : ℕ, Finite (((higherDirectImage f b).obj F).H a)) (q : ℕ) :
    Finite (F.H q) := by sorry
