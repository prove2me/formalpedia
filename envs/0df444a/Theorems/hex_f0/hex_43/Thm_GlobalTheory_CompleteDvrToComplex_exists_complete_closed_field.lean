-- Prove2me | Theorems.hex_f0.hex_43.Thm_GlobalTheory_CompleteDvrToComplex_exists_complete_closed_field
-- name    : GlobalTheory.CompleteDvrToComplex.exists_complete_closed_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:03:43.35872+00:00
-- url     : https://prove2.me/theorems/f043f34b-49e8-5795-8cec-eae35d1f329a
-- title:
--   Complete Dvr To Complex: exists complete closed field
-- statement:
--   The Complete Dvr To Complex construction uses the exists complete closed field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteAlgClosedFieldDvrEmbedding.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteAlgClosedFieldDvrEmbedding.lean#L42-L61

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_49.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormNatEqOne
import Definitions.hex_88.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteAlgClosedFieldDvrEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.CompleteDvrToComplex

theorem GlobalTheory.CompleteDvrToComplex.exists_complete_closed_field :
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V], IsAdicComplete (IsLocalRing.maximalIdeal V) V → Finite (IsLocalRing.ResidueField V) → ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (_ : CharZero C) (_ : Algebra (FractionRing V) C), CExt V (IsLocalRing.maximalIdeal V) C ∧ Nonempty (C ≃+* ℂ) := by sorry
