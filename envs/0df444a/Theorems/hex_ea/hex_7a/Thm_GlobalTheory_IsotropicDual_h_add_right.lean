-- Prove2me | Theorems.hex_ea.hex_7a.Thm_GlobalTheory_IsotropicDual_h_add_right
-- name    : GlobalTheory.IsotropicDual.h_add_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:54:20.623558+00:00
-- url     : https://prove2.me/theorems/ea7a60bd-faa9-59ef-bad6-3bb669b71a6c
-- title:
--   Isotropic Dual: h add right
-- statement:
--   The Isotropic Dual construction uses the h add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTotallyIsotropicDualFamilyInLattice.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTotallyIsotropicDualFamilyInLattice.lean#L21-L22

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTotallyIsotropicDualFamilyInLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.IsotropicDual
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E]
  [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type}
  [AddCommGroup V] [Module E V] (H : HermSp M V)

theorem GlobalTheory.IsotropicDual.h_add_right (x y y' : V) : H.h x (y + y') = H.h x y + H.h x y' := by sorry
