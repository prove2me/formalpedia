-- Prove2me | Theorems.hex_fd.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sgZ_apply
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.sgZ_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:41:15.897452+00:00
-- url     : https://prove2.me/theorems/fddac5c5-4369-55ad-b2ec-8cdc0061533a
-- title:
--   Fam Rec: sg Z apply
-- statement:
--   The Fam Rec construction uses the sg Z apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L120-L126

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.sgZ_apply (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    sgZ L u z = ⌊DV.ur D (plB D z) (L.sg u (plB D z))⌋ := by sorry
