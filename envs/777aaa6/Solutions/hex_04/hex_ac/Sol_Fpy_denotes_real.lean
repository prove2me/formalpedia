-- Prove2me | solution 1 for Fpy.denotes_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:37:12.274171+00:00
-- url     : https://prove2.me/submissions/14cfeff3-9938-4249-b15a-a265a6bd53f0

import Definitions.hex_28.hex_5f.Def_Fpy_Rewrite_Basic
import Definitions.hex_b7.hex_c3.Def_Fpy_FormatInference_Domain
import Definitions.hex_9a.hex_a3.Def_Mpfx_DoubleRounding_Special
import Definitions.hex_49.hex_7f.Def_Fpy_Rewrite_Separate

set_option autoImplicit true
open Fpy
open Mpfx
variable {L : Signature} {D : FormatDomain} {Φ : Program L} {X : Set Var}
namespace Fpy
theorem _root_.solution : Denotes Φ .real .real :=
  fun _ _ => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .real⟩
end Fpy
