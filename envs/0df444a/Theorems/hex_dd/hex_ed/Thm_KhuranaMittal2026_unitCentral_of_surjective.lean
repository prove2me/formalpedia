-- Prove2me | Theorems.hex_dd.hex_ed.Thm_KhuranaMittal2026_unitCentral_of_surjective
-- name    : KhuranaMittal2026.unitCentral_of_surjective
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:51:58.78204+00:00
-- url     : https://prove2.me/theorems/ddedac11-c4fe-5298-bbbb-4c91c89f02a9
-- title:
--   Homomorphic images of unit-central rings with stable range one are unit-central
-- statement:
--   If f : R -> S is surjective and R is unit-central with stable range one, then S is unit-central.
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Section 1

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem unitCentral_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hs : StableRangeOne R) (hu : UnitCentral R) :
    UnitCentral S := by
  sorry

end KhuranaMittal2026
