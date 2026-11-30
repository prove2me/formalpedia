-- Prove2me | Theorems.hex_e6.hex_4f.Thm_GlobalTheory_T_vector_space_has_basis_of_dimension
-- name    : GlobalTheory.T.vector_space_has_basis_of_dimension
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:00.164248+00:00
-- url     : https://prove2.me/theorems/e64f2aea-cb6a-51aa-b914-36c7f50b8b36
-- title:
--   T: vector space has basis of dimension
-- statement:
--   The T construction uses the vector space has basis of dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VectorSpaceHasBasisOfDimensionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VectorSpaceHasBasisOfDimensionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorSpaceHasBasisOfDimension
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_6a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorSpaceHasBasisOfDimensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vector_space_has_basis_of_dimension : ∀ {R : Type} [CommRing R] (_ : IsField R) {M : Type} [AddCommGroup M] [Module R M] (g : ℕ), VB R M g → Nonempty (Module.Basis (Fin g) R M) := by sorry
