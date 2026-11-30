-- Prove2me | Theorems.hex_ea.hex_07.Thm_Formalism_L2_Pj_conj_mem_AA
-- name    : Formalism.L2.Pj.conj_mem_AA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:39:51.702799+00:00
-- url     : https://prove2.me/theorems/ea079eb6-a285-4e01-86d2-ae93a3726aeb
-- title:
--   Pj: conj mem AA
-- statement:
--   The Pj construction uses the conj mem AA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L123-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L123-L136

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarUnitaryHost

theorem Formalism.L2.Pj.conj_mem_AA (D : D7) {a : D.host.E} (ha : a ∈ D.host.AAbar) : D.host.conj a ∈ D.host.AA := by sorry
