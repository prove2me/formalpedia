-- Prove2me | Theorems.hex_fd.hex_32.Thm_GlobalTheory_TwTrUnit_isHecke_indicator
-- name    : GlobalTheory.TwTrUnit.isHecke_indicator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:46:03.309517+00:00
-- url     : https://prove2.me/theorems/fd325a95-0b34-5751-ab88-c2bc2ba7af3a
-- title:
--   Tw Tr Unit: is Hecke indicator
-- statement:
--   The Tw Tr Unit construction uses the is Hecke indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedTraceIndicatorLevelLocalUnitary.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedTraceIndicatorLevelLocalUnitary.lean#L23-L32

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceIndicatorLevelLocalUnitary
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TwTrUnit

theorem GlobalTheory.TwTrUnit.isHecke_indicator {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K K' : Subgroup G}
    (hK : IsCompact (K : Set G)) (ho : IsOpen (K' : Set G)) (hle : K' ≤ K) :
    IsHecke K' ((K' : Set G).indicator (1 : G → ℂ)) := by sorry
