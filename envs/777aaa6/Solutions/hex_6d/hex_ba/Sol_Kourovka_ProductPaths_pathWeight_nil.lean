-- Prove2me | solution 1 for Kourovka.ProductPaths.pathWeight_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:39:04.52518+00:00
-- url     : https://prove2.me/submissions/0e832cf7-f77b-4e5e-aad4-06c840c0f44e

import Definitions.hex_c4.hex_74.Def_Kourovka_CenterWeight
import Definitions.hex_f0.hex_d6.Def_Kourovka_Paths
import Definitions.hex_48.hex_83.Def_Kourovka_PathWeight
import Theorems.hex_91.hex_a2.Thm_Kourovka_AbelianWeight_weight_congr
import Theorems.hex_12.hex_a0.Thm_Kourovka_CenterWeight_weight_congr
import Theorems.hex_af.hex_69.Thm_Kourovka_SolvableWeight_weight_congr


set_option autoImplicit true
open Kourovka
open Kourovka.ProductPaths
variable {A B : Type*} [Group A] [Group B]
namespace Kourovka.ProductPaths
theorem _root_.solution (f : A × B →* A × B) :
    pathWeight f [] = CenterWeight.weight (A × B) :=
  (CenterWeight.weight_congr
    (MonoidHom.ofInjective (f := MonoidHom.id (A × B)) Function.injective_id)).symm
end Kourovka.ProductPaths
