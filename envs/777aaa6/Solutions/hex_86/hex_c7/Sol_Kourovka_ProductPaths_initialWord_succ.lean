-- Prove2me | solution 1 for Kourovka.ProductPaths.initialWord_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:39:35.607187+00:00
-- url     : https://prove2.me/submissions/1d621a17-950b-44ef-8628-17477481d8a9

import Definitions.hex_48.hex_83.Def_Kourovka_PathWeight
import Definitions.hex_b5.hex_b9.Def_Kourovka_FinitePaths
import Mathlib.Data.List.OfFn
import Definitions.hex_7e.hex_8c.Def_Kourovka_LivePaths
import Theorems.hex_fd.hex_1a.Thm_Kourovka_ProductPaths_axis_false
import Theorems.hex_3b.hex_da.Thm_Kourovka_ProductPaths_axis_true
import Theorems.hex_ea.hex_76.Thm_Kourovka_ProductPaths_path_cons
import Theorems.hex_b2.hex_95.Thm_Kourovka_ProductPaths_path_nil
attribute [local simp] Kourovka.ProductPaths.axis_false
attribute [local simp] Kourovka.ProductPaths.axis_true
attribute [local simp] Kourovka.ProductPaths.path_cons
attribute [local simp] Kourovka.ProductPaths.path_nil



set_option autoImplicit true
open Kourovka
open Kourovka.ProductPaths
variable {A B : Type*} [Group A] [Group B]
namespace Kourovka.ProductPaths
theorem _root_.solution (n : ℕ) (x : ℕ → Bool) :
    initialWord (n + 1) x = x 0 :: initialWord n (FinitePaths.shift x) := by
  simp only [initialWord, List.ofFn_succ]
  rfl
end Kourovka.ProductPaths
