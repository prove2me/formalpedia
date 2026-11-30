-- Prove2me | Theorems.hex_df.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sgZ_off
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.sgZ_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:19:43.900091+00:00
-- url     : https://prove2.me/theorems/dff60d59-8250-5400-84f7-1e3c057ef2e2
-- title:
--   Fam Rec: sg Z off
-- statement:
--   The Fam Rec construction uses the sg Z off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L851-L853
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L851-L853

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
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.sgZ_off (u : D.what₂.Word) {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∉ SOf L) : sgZ L u z = 0 := by sorry
