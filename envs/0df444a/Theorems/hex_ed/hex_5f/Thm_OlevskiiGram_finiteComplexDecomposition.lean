-- Prove2me | Theorems.hex_ed.hex_5f.Thm_OlevskiiGram_finiteComplexDecomposition
-- name    : OlevskiiGram.finiteComplexDecomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:32:44.52012+00:00
-- url     : https://prove2.me/theorems/ed5f412c-c071-5294-855a-b6040b2df8b0
-- title:
--   Olevskii Gram: finite Complex Decomposition
-- statement:
--   Finite complex rank-one decomposition of a Hermitian matrix `0 ≤ G ≤ I` by
--   vectors with coordinatewise norm at most one.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L174-L222
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L174-L222

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.finiteComplexDecomposition
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) :
    HasRealConvexDecomposition (Sum n n) →
    ComplexHermitian G → ComplexLoewnerBetweenZeroAndOne G →
      ∃ (m : ℕ) (_hm : 0 < m) (p : Fin m → ℝ) (ζ : Fin m → n → ℂ),
        (∀ r, 0 ≤ p r) ∧
        (∑ r, p r = 1) ∧
        (∀ r j, ‖ζ r j‖ ≤ 1) ∧
        ∀ j k, G j k = ∑ r, (p r : ℂ) * ζ r j * star (ζ r k) := by sorry
