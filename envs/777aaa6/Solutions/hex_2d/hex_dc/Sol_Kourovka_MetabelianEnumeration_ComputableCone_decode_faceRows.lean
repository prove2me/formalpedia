-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.ComputableCone.decode_faceRows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:03:11.466091+00:00
-- url     : https://prove2.me/submissions/9dc629c5-99ce-4163-b37e-e674e8949241

import Definitions.hex_60.hex_8b.Def_Kourovka_Polyhedral_ComputableFourierMotzkin
import Definitions.hex_f6.hex_6b.Def_Kourovka_Polyhedral_ConeVerifier
import Definitions.hex_9f.hex_78.Def_Kourovka_Polyhedral_ComputableCone
import Theorems.hex_44.hex_d6.Thm_Kourovka_MetabelianEnumeration_ComputableCone_decode_coordinate
import Theorems.hex_c7.hex_8f.Thm_Kourovka_MetabelianEnumeration_ComputableCone_decode_cubeRows

set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableCone
open ComputableIntegers
open ComputableFourierMotzkin (RowCode decodeRow)
namespace Kourovka.MetabelianEnumeration.ComputableCone
theorem _root_.solution (n : ℕ) (i : Fin n) (sign : ℤ) :
    (faceRows n i sign).map (decodeRow n) = ConeVerifier.faceRows i (sign : ℚ) := by
  simp only [faceRows, List.map_append, List.map_cons, List.map_nil, decode_coordinate,
    decode_cubeRows, Int.cast_one, Int.cast_neg, ConeVerifier.faceRows]
end Kourovka.MetabelianEnumeration.ComputableCone
