-- Prove2me | Theorems.hex_f0.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_roundDn_ofM
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundDn_ofM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:34.609127+00:00
-- url     : https://prove2.me/theorems/f09cf877-aa82-5422-a68a-38f4e0586253
-- title:
--   Local Lattice Bases: rnd round Dn of M
-- statement:
--   The Local Lattice Bases construction uses the rnd round Dn of M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PUpNat.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PUpNat.lean#L47-L48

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundDn_ofM (Tf : FormsTied D u) (hL : RDnLocM Tf) : Formalism.MainNotions.product_first_zeroth_parts.RoundDn D u := by sorry
