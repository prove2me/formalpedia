-- Prove2me | Theorems.hex_e7.hex_18.Thm_WeilConjectures_Etale_divMap_exact_sections
-- name    : WeilConjectures.Etale.divMap_exact_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:27:07.963063+00:00
-- url     : https://prove2.me/theorems/e718a0b8-563b-538d-80f3-d5a609f2f477
-- title:
--   A section of $j_*\mathbb G_{m,\eta}$ with zero divisor comes from $\mathbb G_m$
-- statement:
--   Let $k$ be a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed. For every étale $X$-scheme $V$ and every section $s$ of $j_*\mathbb G_{m,\eta}$ over $V$ whose divisor is $0$, there is a section $t$ of $\mathbb G_{m,X}$ over $V$ mapping to $s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_e1.Def_WeilConjectures_Etale_DivisorExact

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} [IsIntegral X]
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg
variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]
variable [IsAlgClosed k]
include c

theorem WeilConjectures.Etale.divMap_exact_sections (V : X.Etale) (s : ToType ((Gpush X).obj.obj (op V)))
    (hs : (divMap c).hom.app (op V) s = 0) : ∃ t, (incl X).hom.app (op V) t = s := by sorry
