-- Prove2me | Theorems.hex_ea.hex_76.Thm_Kourovka_ProductPaths_path_cons
-- name    : Kourovka.ProductPaths.path_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T03:29:12.302058+00:00
-- url     : https://prove2.me/theorems/ea76f337-c031-454d-87eb-9975dbf67785
-- title:
--   Product Paths: path cons
-- statement:
--   The Product Paths construction uses the path cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-5-38/blob/4330f0513173258259f0585d1c1b8a624fda59d2/Kourovka/Paths.lean#L34-L35
-- source:
--   https://github.com/Achxy/k-5-38/blob/4330f0513173258259f0585d1c1b8a624fda59d2/Kourovka/Paths.lean#L34-L35

import Definitions.hex_80.hex_11.Def_Kourovka_Components
import Mathlib.Data.List.Basic
import Definitions.hex_f0.hex_d6.Def_Kourovka_Paths
set_option autoImplicit true
open Kourovka
open Kourovka.ProductPaths
variable {A B : Type*} [Group A] [Group B]

theorem Kourovka.ProductPaths.path_cons (f : A × B →* A × B) (i : Bool) (is : List Bool) (x : A × B) :
    path f (i :: is) x = axis i (f (path f is x)) := by sorry

attribute [defeq] Kourovka.ProductPaths.path_cons
