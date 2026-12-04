-- Prove2me | Theorems.hex_fa.hex_af.Thm_GroundTheory_Global_existsUnique_pow_eq_one_of_isPrimitiveRoot
-- name    : GroundTheory.Global.existsUnique_pow_eq_one_of_isPrimitiveRoot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:39:55.830476+00:00
-- url     : https://prove2.me/theorems/faaf4539-89e4-5585-90f7-5659603e4c0a
-- title:
--   Global: exists Unique pow eq one of is Primitive Root
-- statement:
--   The Global construction uses the exists Unique pow eq one of is Primitive Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismLift.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismLift.lean#L31-L39

import Mathlib
import Definitions.hex_88.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNumberField
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open Polynomial NumberField IsDedekindDomain IsLocalRing
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)

theorem GroundTheory.Global.existsUnique_pow_eq_one_of_isPrimitiveRoot {ζ : R} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : S) ≠ 0) {w : S} (hw : w ^ n = 1) :
    ∃! η : R, η ^ n = 1 ∧ f η = w := by sorry
