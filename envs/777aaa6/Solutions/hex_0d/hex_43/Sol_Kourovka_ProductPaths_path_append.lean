-- Prove2me | solution 1 for Kourovka.ProductPaths.path_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:30:22.738162+00:00
-- url     : https://prove2.me/submissions/9f2d2f66-319f-4560-b346-b5c1c715652a

import Definitions.hex_80.hex_11.Def_Kourovka_Components
import Mathlib.Data.List.Basic
import Definitions.hex_f0.hex_d6.Def_Kourovka_Paths
import Theorems.hex_fd.hex_1a.Thm_Kourovka_ProductPaths_axis_false
import Theorems.hex_3b.hex_da.Thm_Kourovka_ProductPaths_axis_true
import Theorems.hex_b2.hex_95.Thm_Kourovka_ProductPaths_path_nil
import Theorems.hex_ea.hex_76.Thm_Kourovka_ProductPaths_path_cons
attribute [local simp] Kourovka.ProductPaths.axis_false
attribute [local simp] Kourovka.ProductPaths.axis_true
attribute [local simp] Kourovka.ProductPaths.path_nil
attribute [local simp] Kourovka.ProductPaths.path_cons

set_option autoImplicit true
open Kourovka
open Kourovka.ProductPaths
variable {A B : Type*} [Group A] [Group B]
namespace Kourovka.ProductPaths
theorem _root_.solution (f : A × B →* A × B) (u v : List Bool) :
    path f (u ++ v) = (path f u).comp (path f v) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, path, ih]; rfl
end Kourovka.ProductPaths
