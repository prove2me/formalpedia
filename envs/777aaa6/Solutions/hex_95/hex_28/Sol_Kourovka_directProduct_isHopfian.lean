-- Prove2me | solution 1 for Kourovka.directProduct_isHopfian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:47:42.840178+00:00
-- url     : https://prove2.me/submissions/ee8fd7b2-f642-434b-aa74-df3bbc5a9b70

import Definitions.hex_59.hex_c5.Def_Kourovka_DiagonalCongruence
import Definitions.hex_b8.hex_70.Def_Kourovka_CentralProductPowers
import Definitions.hex_00.hex_2a.Def_Kourovka_EventualCentrality
import Definitions.hex_7a.hex_3f.Def_Kourovka_CentralHopfian
import Theorems.hex_35.hex_28.Thm_Kourovka_injective_of_positive_iterate
import Theorems.hex_2c.hex_79.Thm_Kourovka_injective_of_central_offDiagonal_hopfian
import Theorems.hex_8e.hex_c1.Thm_Kourovka_ProductPaths_iterateHom_surjective
import Theorems.hex_89.hex_d3.Thm_Kourovka_exists_central_offDiagonal_iterate


set_option autoImplicit true
open Kourovka
variable {A B : Type*} [Group A] [Group B]
namespace Kourovka
theorem _root_.solution [Group.FG A] [Group.FG B] [IsSolvable A] [IsSolvable B]
    (hA : IsHopfian A) (hB : IsHopfian B) : IsHopfian (A × B) := by
  intro f hf
  obtain ⟨m, hm, h12, h21⟩ := exists_central_offDiagonal_iterate f hf
  have hi := injective_of_central_offDiagonal_hopfian hA hB (ProductPaths.iterateHom f m)
    (ProductPaths.iterateHom_surjective f hf m) h12 h21
  exact injective_of_positive_iterate f hm hi
end Kourovka
