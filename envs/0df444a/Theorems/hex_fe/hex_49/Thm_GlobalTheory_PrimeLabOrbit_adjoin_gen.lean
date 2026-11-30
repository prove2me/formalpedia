-- Prove2me | Theorems.hex_fe.hex_49.Thm_GlobalTheory_PrimeLabOrbit_adjoin_gen
-- name    : GlobalTheory.PrimeLabOrbit.adjoin_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:09:04.332672+00:00
-- url     : https://prove2.me/theorems/fe493f57-7ca1-52e6-82dc-f0c37d20c404
-- title:
--   Prime Lab Orbit: adjoin gen
-- statement:
--   The Prime Lab Orbit construction uses the adjoin gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean#L55-L58

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_b1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonicIrreducibleInjectRegularCharacterOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.PrimeLabOrbit
variable {g : ℕ} [hg : Fact g.Prime]
variable {d : ℕ} {P : (ZMod g)[X]} (hP : IsPrimeLab d P)
include hP

theorem GlobalTheory.PrimeLabOrbit.adjoin_gen : ∀ y : AdjoinRoot P, ∃ Q : (ZMod g)[X], aeval (AdjoinRoot.root P) Q = y := by sorry
