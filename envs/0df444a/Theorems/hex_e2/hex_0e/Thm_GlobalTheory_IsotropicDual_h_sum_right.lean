-- Prove2me | Theorems.hex_e2.hex_0e.Thm_GlobalTheory_IsotropicDual_h_sum_right
-- name    : GlobalTheory.IsotropicDual.h_sum_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:54:24.888862+00:00
-- url     : https://prove2.me/theorems/e20ef523-80de-5e93-8c53-ec98ba58a60b
-- title:
--   Isotropic Dual: h sum right
-- statement:
--   The Isotropic Dual construction uses the h sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTotallyIsotropicDualFamilyInLattice.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTotallyIsotropicDualFamilyInLattice.lean#L27-L30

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

theorem GlobalTheory.IsotropicDual.h_sum_right {ι : Type} (s : Finset ι) (x : V) (v : ι → V) :
    H.h x (∑ i ∈ s, v i) = ∑ i ∈ s, H.h x (v i) := by sorry
