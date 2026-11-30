-- Prove2me | solution 1 for Kourovka.ProductPaths.nonabelian_prefix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:38:28.430254+00:00
-- url     : https://prove2.me/submissions/c0c966df-49dc-499a-a843-783fc028e4f1

import Definitions.hex_80.hex_11.Def_Kourovka_Components
import Mathlib.Data.List.Basic
import Definitions.hex_f0.hex_d6.Def_Kourovka_Paths
import Theorems.hex_fd.hex_1a.Thm_Kourovka_ProductPaths_axis_false
import Theorems.hex_3b.hex_da.Thm_Kourovka_ProductPaths_axis_true
import Theorems.hex_b2.hex_95.Thm_Kourovka_ProductPaths_path_nil
import Theorems.hex_ea.hex_76.Thm_Kourovka_ProductPaths_path_cons
import Theorems.hex_0d.hex_43.Thm_Kourovka_ProductPaths_path_append
attribute [local simp] Kourovka.ProductPaths.axis_false
attribute [local simp] Kourovka.ProductPaths.axis_true
attribute [local simp] Kourovka.ProductPaths.path_nil
attribute [local simp] Kourovka.ProductPaths.path_cons

set_option autoImplicit true
open Kourovka
open Kourovka.ProductPaths
variable {A B : Type*} [Group A] [Group B]
namespace Kourovka.ProductPaths
theorem _root_.solution (f : A × B →* A × B) (u v : List Bool)
    (h : Nonabelian f (u ++ v)) : Nonabelian f u := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨path f v x, path f v y, by simpa only [path_append, MonoidHom.comp_apply] using h⟩
end Kourovka.ProductPaths
