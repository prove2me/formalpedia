-- Prove2me | Theorems.hex_ec.hex_0b.Thm_GlobalTheory_AbelianPDiv_one_left
-- name    : GlobalTheory.AbelianPDiv.one_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:52:31.312342+00:00
-- url     : https://prove2.me/theorems/ec0b8c73-a4a4-548b-96e6-407baacfe170
-- title:
--   Abelian PDiv: one left
-- statement:
--   The Abelian PDiv construction uses the one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean#L34-L36

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianPDiv
open PDiv
variable {O : Type} [CommRing O] {A : Over (Sp O)} [GrpObj A]
variable {N : ℕ} {R : Type} [CommRing R] [Algebra O R]

theorem GlobalTheory.AbelianPDiv.one_left (B : Type) [CommRing B] [Algebra O B] :
    (1 : SpAlg O B ⟶ A).left = spMap (algebraMap O B) ≫ η[A].left := by sorry
