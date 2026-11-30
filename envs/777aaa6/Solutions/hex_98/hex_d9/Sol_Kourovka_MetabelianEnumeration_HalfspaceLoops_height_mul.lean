-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.HalfspaceLoops.height_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T07:52:31.750834+00:00
-- url     : https://prove2.me/submissions/c7ae8a8a-8cd1-4c2a-820d-6e8e3944bbf6

import Definitions.hex_39.hex_47.Def_Kourovka_Halfspaces_HalfspaceLoops
import Definitions.hex_95.hex_c5.Def_Kourovka_Halfspaces_HalfspaceLoopModule
import Theorems.hex_1c.hex_5b.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_difference_one
import Theorems.hex_41.hex_a8.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_height_one
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.difference_one
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.height_one

set_option autoImplicit true
noncomputable section
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.HalfspaceLoops
open HalfspaceGeometry HalfspaceModule ValuationModule
variable {E L X : Type} [Group E] [AddCommGroup L]
variable (π : E →* Multiplicative L)
variable [IsMulCommutative π.ker]
omit [IsMulCommutative ↥π.ker]
namespace Kourovka.MetabelianEnumeration.HalfspaceLoops
theorem _root_.solution (χ : L →+ ℝ) (g h : E) :
    height π χ (g * h) = height π χ g + height π χ h := by
  simp [height]
end Kourovka.MetabelianEnumeration.HalfspaceLoops
