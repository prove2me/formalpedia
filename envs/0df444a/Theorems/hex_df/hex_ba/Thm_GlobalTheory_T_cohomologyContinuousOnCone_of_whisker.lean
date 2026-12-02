-- Prove2me | Theorems.hex_df.hex_ba.Thm_GlobalTheory_T_cohomologyContinuousOnCone_of_whisker
-- name    : GlobalTheory.T.cohomologyContinuousOnCone_of_whisker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:26:03.528322+00:00
-- url     : https://prove2.me/theorems/dfba13cf-6bdb-52f4-a513-7490826681d9
-- title:
--   T: cohomology Continuous On Cone of whisker
-- statement:
--   The T construction uses the cohomology Continuous On Cone of whisker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousOnConeOfWhiskerStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousOnConeOfWhiskerStatement.lean#L6-L7

import Mathlib
import Definitions.hex_34.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousOnConeOfWhisker
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_5f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousOnConeOfWhiskerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cohomologyContinuousOnCone_of_whisker : ∀ (R : Type) [CommRing R] (F : Shv R) (I : Type) [SmallCategory I] [IsCofiltered I] (I' : Type) [SmallCategory I'] [IsCofiltered I'] (L : I' ⥤ I) (G : I ⥤ Spc) (c : Cone G), (∀ i, ∃ i', Nonempty (L.obj i' ⟶ i)) → ContCone R F (c.whisker L) → ContCone R F c := by sorry
