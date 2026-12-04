-- Prove2me | Theorems.hex_fd.hex_31.Thm_GlobalTheory_AbelianPDiv_exists_isPullback
-- name    : GlobalTheory.AbelianPDiv.exists_isPullback
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:47:38.129654+00:00
-- url     : https://prove2.me/theorems/fd3196a2-fc3b-55ea-9041-28ab736ace27
-- title:
--   Abelian PDiv: exists is Pullback
-- statement:
--   The Abelian PDiv construction uses the exists is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean#L64-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean#L64-L97

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Theorems.hex_7f.hex_87.Thm_GlobalTheory_Diag_exists_isPullback
import Theorems.hex_e2.hex_84.Thm_GlobalTheory_GenScheme_exists_isPullback
import Theorems.hex_52.hex_3a.Thm_GlobalTheory_TorusTrivial_exists_isPullback
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem GlobalTheory.AbelianPDiv.exists_isPullback (hA : IsAbelianScheme A) (hN : 1 ≤ N) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (y : SpAlg O R ⟶ A), Module.Finite O R ∧
      Module.Projective O R ∧
      IsPullback y.left (spMap (algebraMap O R)) (mulN A N).left η[A].left := by sorry
