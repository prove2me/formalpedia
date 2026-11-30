-- Prove2me | Theorems.hex_ee.hex_f1.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_algMap_ne__a20387bbf805
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_FamRec_algMap_ne__a20387bbf805
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:41:45.764104+00:00
-- url     : https://prove2.me/theorems/eef1e1dc-79e2-5c7d-8060-ab63ca77b00b
-- title:
--   P2 M Formalism L2 Global Theory Theory Fam Rec alg Map ne  a20387bbf805: P2 M Formalism L2 Global Theory Theory Fam Rec alg Map ne  a20387bbf805
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Fam Rec alg Map ne  a20387bbf805 construction uses the P2 M Formalism L2 Global Theory Theory Fam Rec alg Map ne  a20387bbf805 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L582-L584
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L582-L584

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K

theorem P2M_Formalism_L2_GlobalTheoryTheory_FamRec_algMap_ne__a20387bbf805 {d : 𝓞 K} (hd : d ≠ 0) : algebraMap (𝓞 K) K d ≠ 0 := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«FamRec».«algMap_ne'» := P2M_Formalism_L2_GlobalTheoryTheory_FamRec_algMap_ne__a20387bbf805
