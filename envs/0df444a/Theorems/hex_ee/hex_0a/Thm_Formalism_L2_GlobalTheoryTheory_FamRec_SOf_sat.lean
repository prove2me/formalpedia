-- Prove2me | Theorems.hex_ee.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_SOf_sat
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.SOf_sat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:19:21.142959+00:00
-- url     : https://prove2.me/theorems/ee0a1815-4a3d-53f4-be0e-588c6d9b5e1d
-- title:
--   Fam Rec: SOf sat
-- statement:
--   The Fam Rec construction uses the SOf sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1032-L1035
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1032-L1035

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
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.SOf_sat {z z' : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∈ SOf L) (h : LChain2.prBelow z' = LChain2.prBelow z) :
    z' ∈ SOf L := by sorry
