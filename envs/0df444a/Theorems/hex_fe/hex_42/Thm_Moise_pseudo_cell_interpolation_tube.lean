-- Prove2me | Theorems.hex_fe.hex_42.Thm_Moise_pseudo_cell_interpolation_tube
-- name    : Moise.pseudo_cell_interpolation_tube
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:38:19.015093+00:00
-- url     : https://prove2.me/theorems/fe4290fa-d65c-5a47-a6b4-9814a4bbf718
-- title:
--   Pseudo-Cell Interpolation in a Tube (Theorem 32.1)
-- statement:
--   Given two combinatorial $3$-cells $C_1, C_2$ in $\mathbb{R}^3$ meeting in a combinatorial $2$-cell $D \subseteq \mathrm{Bd}\,C_1 \cap \mathrm{Bd}\,C_2$, a point $P$ in the $2$-manifold interior of $D$, and a closed neighborhood $W \subseteq C_1 \cup C_2$ of $D \setminus (\{P\} \cup \partial D)$, there exists a finite polyhedron $|E| \subseteq W$ separating $v_1 \in \mathrm{Int}\,C_1$ from $v_2 \in \mathrm{Int}\,C_2$ in $\mathrm{Int}(C_1 \cup C_2)$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 32, Theorem 32.1, p. 223

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_c2.hex_fa.Def_Moise_PLApprox3D

namespace Moise

theorem pseudo_cell_interpolation_tube
    (C₁ C₂ D : EuclideanComplex 3)
    (hC₁ : C₁.IsFinite ∧ IsCombinatorialCell 3 C₁)
    (hC₂ : C₂.IsFinite ∧ IsCombinatorialCell 3 C₂)
    (hD : D.IsFinite ∧ IsCombinatorialCell 2 D)
    (hinter : C₁.polyhedron ∩ C₂.polyhedron = D.polyhedron)
    (hD_bd : D.polyhedron ⊆ Subtype.val '' manifoldBoundary 3 C₁.polyhedron ∧
      D.polyhedron ⊆ Subtype.val '' manifoldBoundary 3 C₂.polyhedron)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 3))
    (hv₁ : v₁ ∈ interior C₁.polyhedron) (hv₂ : v₂ ∈ interior C₂.polyhedron)
    (P : EuclideanSpace ℝ (Fin 3)) (hP : P ∈ Subtype.val '' manifoldInterior 2 D.polyhedron)
    (W : Set (EuclideanSpace ℝ (Fin 3))) (hW_closed : IsClosed W)
    (hW_sub : W ⊆ C₁.polyhedron ∪ C₂.polyhedron)
    (hW_nbhd : D.polyhedron \ {P} ⊆ interior W ∪ Subtype.val '' {y : D.polyhedron |
      y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 D, τ.carrier}) :
    ∃ (E : EuclideanComplex 3),
      E.IsFinite ∧ E.polyhedron ⊆ W ∧
      SeparatesIn
        (Subtype.val ⁻¹' E.polyhedron : Set ↥(interior (C₁.polyhedron ∪ C₂.polyhedron)))
        ({⟨v₁, interior_mono Set.subset_union_left hv₁⟩} :
          Set ↥(interior (C₁.polyhedron ∪ C₂.polyhedron)))
        ({⟨v₂, interior_mono Set.subset_union_right hv₂⟩} :
          Set ↥(interior (C₁.polyhedron ∪ C₂.polyhedron))) := by sorry

end Moise
