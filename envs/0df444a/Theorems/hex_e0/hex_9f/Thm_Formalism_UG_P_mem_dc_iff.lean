-- Prove2me | Theorems.hex_e0.hex_9f.Thm_Formalism_UG_P_mem_dc_iff
-- name    : Formalism.UG.P.mem_dc_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:17:21.772646+00:00
-- url     : https://prove2.me/theorems/e09f8093-e670-4d88-ac71-680ccaedb68e
-- title:
--   P: mem dc iff
-- statement:
--   The P construction uses the mem dc iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Heckebasic.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Heckebasic.lean#L15-L23

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_09.hex_ba.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Heckebasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {G : Type} [Group G]

theorem Formalism.UG.P.mem_dc_iff (K : Subgroup G) (g x : G) :
    x ∈ DoubleCoset.doubleCoset g (K : Set G) (K : Set G) ↔
      ∃ a : K, ∃ b : K, x = (a : G) * g * b := by sorry
