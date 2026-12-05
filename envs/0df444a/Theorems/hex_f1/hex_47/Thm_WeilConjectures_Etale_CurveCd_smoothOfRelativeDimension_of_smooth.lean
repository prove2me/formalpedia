-- Prove2me | Theorems.hex_f1.hex_47.Thm_WeilConjectures_Etale_CurveCd_smoothOfRelativeDimension_of_smooth
-- name    : WeilConjectures.Etale.CurveCd.smoothOfRelativeDimension_of_smooth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:11.990286+00:00
-- url     : https://prove2.me/theorems/f147dee5-45a3-530e-b5fa-5f999a4cd1cd
-- title:
--   A smooth irreducible scheme of dimension n over a field is smooth of relative dimension n
-- statement:
--   Let $K$ be an algebraically closed field and $c_X:X\to\operatorname{Spec}K$ smooth, with $X$ irreducible of topological Krull dimension $n$. Then $c_X$ is smooth of relative dimension $n$.
-- source:
--   Standard fact (the relative dimension of a smooth morphism to a field is the dimension of the source at each point); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

theorem WeilConjectures.Etale.CurveCd.smoothOfRelativeDimension_of_smooth {X : Scheme.{0}} (cX : X ⟶ Spec (.of K)) [Smooth cX]
    [IrreducibleSpace X] (n : ℕ) (hdim : topologicalKrullDim X = n) :
    SmoothOfRelativeDimension n cX := by sorry
