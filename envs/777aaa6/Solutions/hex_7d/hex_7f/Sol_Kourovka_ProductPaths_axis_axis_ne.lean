-- Prove2me | solution 1 for Kourovka.ProductPaths.axis_axis_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:40:28.226512+00:00
-- url     : https://prove2.me/submissions/650c12bf-de69-4de8-b3ac-bfa9fdb22223

import Definitions.hex_f9.hex_af.Def_Kourovka_PathExtension
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Definitions.hex_5f.hex_b1.Def_Kourovka_PathExpansion
import Theorems.hex_d0.hex_7d.Thm_Kourovka_ProductPaths_iterateHom_apply
import Theorems.hex_b5.hex_07.Thm_Kourovka_ProductPaths_axis_axis_same
import Theorems.hex_fd.hex_1a.Thm_Kourovka_ProductPaths_axis_false
import Theorems.hex_3b.hex_da.Thm_Kourovka_ProductPaths_axis_true
import Theorems.hex_ea.hex_76.Thm_Kourovka_ProductPaths_path_cons
import Theorems.hex_b2.hex_95.Thm_Kourovka_ProductPaths_path_nil
attribute [local simp] Kourovka.ProductPaths.axis_false
attribute [local simp] Kourovka.ProductPaths.axis_true
attribute [local simp] Kourovka.ProductPaths.path_cons
attribute [local simp] Kourovka.ProductPaths.path_nil


attribute [local simp] Kourovka.ProductPaths.iterateHom_apply
attribute [local simp] Kourovka.ProductPaths.axis_axis_same

set_option autoImplicit true
open Kourovka
open Kourovka.ProductPaths
variable {A B : Type*} [Group A] [Group B]
namespace Kourovka.ProductPaths
theorem _root_.solution (i j : Bool) (hij : i ≠ j) (x : A × B) : axis i (axis j x) = 1 := by
  cases i <;> cases j <;> simp_all
end Kourovka.ProductPaths
