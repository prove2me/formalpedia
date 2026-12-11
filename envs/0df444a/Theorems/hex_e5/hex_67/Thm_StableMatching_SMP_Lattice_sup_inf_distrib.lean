-- Prove2me | Theorems.hex_e5.hex_67.Thm_StableMatching_SMP_Lattice_sup_inf_distrib
-- name    : StableMatching.SMP.Lattice.sup_inf_distrib
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:46:34.674739+00:00
-- url     : https://prove2.me/theorems/e5671a29-52e4-56de-bd51-e2109d28f820
-- title:
--   Join distributes over meet for stable matchings
-- statement:
--   For any three stable matchings of the same instance, in the library's lattice order,
--
--   $$
--   M_1\vee(M_2\wedge M_3)=(M_1\vee M_2)\wedge(M_1\vee M_3).
--   $$
--
--   This records the distributive law for the stable matching lattice.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Distributive.lean#L26-L32
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.Lattice

theorem StableMatching.SMP.Lattice.sup_inf_distrib
    {smp : SMP n}
    (M₁ M₂ M₃ : StableMatching smp) :
    M₁ ⊔ (M₂ ⊓ M₃) = (M₁ ⊔ M₂) ⊓ (M₁ ⊔ M₃) := by sorry
