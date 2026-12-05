-- Prove2me | Theorems.hex_f0.hex_f4.Thm_AlgebraicGeometry_exists_isOpen_connectedComponentIn_fibre_isClopen_of_smooth
-- name    : AlgebraicGeometry.exists_isOpen_connectedComponentIn_fibre_isClopen_of_smooth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:32.210822+00:00
-- url     : https://prove2.me/theorems/f0f461bc-419a-5ee6-baf1-d782fd79ba43
-- title:
--   $X^0$ is open and closed over an open of each closure
-- statement:
--   For $f:X\to Y$ with a section $\sigma$ ($f\circ\sigma=\mathrm{id}$), $X^0$ denotes the set of points $x$ lying in the connected component of the fibre $f^{-1}(f(x))$ that contains $\sigma(f(x))$. Let $f:X\to Y$ be smooth and quasi-compact, $Y$ noetherian, with a section $\sigma$, and $y\in Y$. There are an open $V\ni y$, an open $O$ and a closed $C$ of $X$ such that for $x$ over $V\cap\overline{\{y\}}$: $x\in X^0\iff x\in O\iff x\in C$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 29.3 (tag 055N), p. 86. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_isOpen_connectedComponentIn_fibre_isClopen_of_smooth
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y]
    (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) (y : Y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∃ O : Set X, IsOpen O ∧ ∃ C : Set X, IsClosed C ∧
      ∀ x : X, f x ∈ V ∩ closure {y} →
        (x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)) ↔ x ∈ O) ∧
          (x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)) ↔ x ∈ C) := by sorry
