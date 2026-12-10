-- Prove2me | Theorems.hex_e1.hex_70.Thm_GlobalTheory_T_exists_additiveStructure_of_primitiveDeRhamClass
-- name    : GlobalTheory.T.exists_additiveStructure_of_primitiveDeRhamClass
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:24:29.034063+00:00
-- url     : https://prove2.me/theorems/e170b9f1-3410-5328-b768-659fc573efc6
-- title:
--   T: exists additive Structure of primitive De Rham Class
-- statement:
--   The T construction uses the exists additive Structure of primitive De Rham Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdditiveStructureOfPrimitiveDeRhamClassStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdditiveStructureOfPrimitiveDeRhamClassStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveStructureOfPrimitiveDeRhamClass
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveStructureOfPrimitiveDeRhamClassStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_additiveStructure_of_primitiveDeRhamClass : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (f : Z1 (O (dp0 R) (A.hom ≫ 𝟙 _))), CatCoh.H1.mk _ f ∈ primDR A → ∃ g : Fn2 A, IsAdd (fv f) g := by sorry
