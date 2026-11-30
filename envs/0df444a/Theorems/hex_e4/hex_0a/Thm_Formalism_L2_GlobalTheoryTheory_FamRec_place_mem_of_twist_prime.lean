-- Prove2me | Theorems.hex_e4.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_place_mem_of_twist_prime
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.place_mem_of_twist_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:19:44.958048+00:00
-- url     : https://prove2.me/theorems/e40aac6f-6340-5765-bbfe-4b93d507f882
-- title:
--   Fam Rec: place mem of twist prime
-- statement:
--   The Fam Rec construction uses the place mem of twist prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L71-L73

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.place_mem_of_twist_prime {w : D.what₂.places.Pl} {u : D.what₂.Word} (hw : D.what₂.places.resChar w = (D.mem u).A.T) :
    plF D w ∈ SOf L := by sorry
