-- Prove2me | Theorems.hex_fa.hex_02.Thm_GroundTheory_Automorphic_UnitaryAdmissible_finiteDimensional_of_map_subtype_le
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_of_map_subtype_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:08:26.155159+00:00
-- url     : https://prove2.me/theorems/fa022dc7-4914-5a30-b640-72fa683dd86d
-- title:
--   Unitary Admissible: finite Dimensional of map subtype le
-- statement:
--   The Unitary Admissible construction uses the finite Dimensional of map subtype le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible.lean#L17-L21

import Mathlib
import Definitions.hex_b1.hex_c6.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_FiltrationCocycleLiftCriterion
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open AutomorphicForm Module Set GKTensor CompactRep
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_of_map_subtype_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ V} (R : Submodule ℂ U) {S : Submodule ℂ V} [FiniteDimensional ℂ S]
    (h : R.map U.subtype ≤ S) : FiniteDimensional ℂ R := by sorry
