-- Prove2me | Theorems.hex_e4.hex_47.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_upNat_of_tied
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.upNat_of_tied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:04:36.524671+00:00
-- url     : https://prove2.me/theorems/e4476e29-41ce-5cef-9c34-c94357d64ac4
-- title:
--   Local Lattice Bases: up Nat of tied
-- statement:
--   The Local Lattice Bases construction uses the up Nat of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PUpNat.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PUpNat.lean#L26-L32

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_f9.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PUpNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.upNat_of_tied (Tf : FormsTied D u) : UpNat Tf := by sorry
