-- Prove2me | Theorems.hex_fa.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_exists_pl_over
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.exists_pl_over
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:19:32.551233+00:00
-- url     : https://prove2.me/theorems/fa897d01-5567-5c93-abf7-b23e2892c9e9
-- title:
--   Fam Rec: exists pl over
-- statement:
--   The Fam Rec construction uses the exists pl over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L752-L759
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L752-L759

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.exists_pl_over (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    ∃ z : slopeLatticeData.FinPl K, LChain2.prBelow z = p := by sorry
