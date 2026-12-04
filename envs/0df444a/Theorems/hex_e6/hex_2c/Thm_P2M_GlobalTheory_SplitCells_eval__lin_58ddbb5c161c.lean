-- Prove2me | Theorems.hex_e6.hex_2c.Thm_P2M_GlobalTheory_SplitCells_eval__lin_58ddbb5c161c
-- name    : P2M_GlobalTheory_SplitCells_eval__lin_58ddbb5c161c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:55:23.092298+00:00
-- url     : https://prove2.me/theorems/e62c4719-f1f0-5ed7-a67a-d85d75e1cce8
-- title:
--   P2 M Global Theory Split Cells eval  lin 58ddbb5c161c: P2 M Global Theory Split Cells eval  lin 58ddbb5c161c
-- statement:
--   The P2 M Global Theory Split Cells eval  lin 58ddbb5c161c construction uses the P2 M Global Theory Split Cells eval  lin 58ddbb5c161c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean#L18-L20

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.SplitCells
variable {R : Type} [CommRing R] {N r : ℕ}

theorem P2M_GlobalTheory_SplitCells_eval__lin_58ddbb5c161c {m : Type} {A : Type} [CommRing A] (c : R →+* A) (M : Matrix m (Fin (N + 1)) R) (k : m)
    (w : Fin (N + 1) → A) : eval₂ c w (lin (M k)) = (M.map c).mulVec w k := by sorry

alias «GlobalTheory».«SplitCells».«eval₂_lin» := P2M_GlobalTheory_SplitCells_eval__lin_58ddbb5c161c
