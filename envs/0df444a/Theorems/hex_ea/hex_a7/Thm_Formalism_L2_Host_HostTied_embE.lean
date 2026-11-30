-- Prove2me | Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
-- name    : Formalism.L2.Host.HostTied.embE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:48:30.733898+00:00
-- url     : https://prove2.me/theorems/eaa73231-5e8b-5280-a30e-a7a49874bf80
-- title:
--   Host Tied: emb E
-- statement:
--   The Host Tied construction uses the emb E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L133-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L133-L135

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.HostTied
variable {D : D7} (T : HostTied D)

theorem Formalism.L2.Host.HostTied.embE (x : D.host.E) : T.jLL (D.embE x) = T.fr.j x := by sorry
