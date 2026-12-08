-- Prove2me | Theorems.hex_e9.hex_b7.Thm_Formalism_L2_Ker_Cd_Inhab_single_mem_stdL
-- name    : Formalism.L2.Ker.Cd.Inhab.single_mem_stdL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:21:36.388674+00:00
-- url     : https://prove2.me/theorems/e9b7709d-3938-5390-85dc-122410d6f7ff
-- title:
--   Inhab: single mem std L
-- statement:
--   The Inhab construction uses the single mem std L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdLat.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdLat.lean#L16-L24

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.Inhab
open Formalism.BasicNotions NumberField
variable (D : Car)

theorem Formalism.L2.Ker.Cd.Inhab.single_mem_stdL {N : ℕ} (a : Fin N) : (Pi.single a 1 : Fin N → D.host.E) ∈ Formalism.L2.Ker.Cd.StandardLatticesGL3.stdL D N := by sorry
