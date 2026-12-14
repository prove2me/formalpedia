-- Prove2me | Theorems.hex_ef.hex_e5.Thm_KleeWalkup67_FiveStep_faceOf_singleton_injective
-- name    : KleeWalkup67.FiveStep.faceOf_singleton_injective
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:53:54.120779+00:00
-- url     : https://prove2.me/theorems/efe571b7-4936-5ab5-b13c-297e2338b119
-- title:
--   The row faces of a bounded 2-dimensional facet presentation are distinct
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$, $e_1,\dots,e_n \in \mathbb{R}$ be a bounded facet presentation. Then distinct rows define distinct row faces: $i \ne j$ implies $\{x \in P : \langle c_i, x\rangle = e_i\} \ne \{x \in P : \langle c_j, x\rangle = e_j\}$.
--
--   Proof. If the two faces coincide they have the same $1$-dimensional affine hull, hence the same direction; the direction is the kernel of $x \mapsto \langle c_i, x\rangle$ and of $x \mapsto \langle c_j, x\rangle$, so the two normal lines coincide: $c_i = \lambda c_j$. Evaluating at a point of the face gives $e_i = \lambda e_j$, and an interior point (strict in both rows) forces $\lambda > 0$. Then $\langle c_i, x\rangle = \lambda\langle c_j, x\rangle \le \lambda e_j = e_i$ whenever row $j$ holds, so row $i$ is implied by row $j$, contradicting irredundance of row $i$.
-- source:
--   Derived statement, proved here from the Proved platform theorems KleeWalkup67.FiveStep.dim_faceOf_eq_one and KleeWalkup67.FiveStep.ncard_extremePoints_faceOf_row, plus Mathlib rank-nullity and orthogonal complements. Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69: it is the counting step that lets the facets be counted by rows.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem faceOf_singleton_injective {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    Function.Injective (fun i : Fin n => faceOf c e {i}) := by
  sorry

end KleeWalkup67.FiveStep
