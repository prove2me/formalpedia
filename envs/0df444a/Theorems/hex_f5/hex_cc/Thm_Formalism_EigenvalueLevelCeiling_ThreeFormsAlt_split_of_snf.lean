-- Prove2me | Theorems.hex_f5.hex_cc.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_split_of_snf
-- name    : Formalism.EigenvalueLevelCeiling.ThreeFormsAlt.split_of_snf
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:28:56.977665+00:00
-- url     : https://prove2.me/theorems/f5cc7d43-0f30-4985-b7d5-2783149cebe3
-- title:
--   Three Forms Alt: split of snf
-- statement:
--   The Three Forms Alt construction uses the split of snf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicMackeyProofs/ThreeForms.lean#L183-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicMackeyProofs/ThreeForms.lean#L183-L266

import Definitions.hex_2b.hex_64.Def_Formalism_MirabolicMackeyTheory_StatementL
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt
variable {O K Z : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [ValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup Z] [Module K Z] [Module O Z]
  [IsScalarTower O K Z]

theorem Formalism.EigenvalueLevelCeiling.ThreeFormsAlt.split_of_snf (N NB : Submodule O Z) (a : O) (ha : a ≠ 0)
    {ι : Type*} [Fintype ι] {n : ℕ} (snf : Basis.SmithNormalForm (NB.comap N.subtype) ι n) :
    ∃ W : Submodule K Z,
      (∀ x ∈ N, ∃ y ∈ N, ∃ t ∈ N, y ∈ W ∧ a • t ∈ NB ∧ x = y + t) ∧
      (∀ x ∈ W, a • x ∈ N → a • x ∈ NB → x ∈ N) := by sorry
