-- Prove2me | Theorems.hex_dc.hex_8e.Thm_GlobalTheory_T_trace_pairing_nondegenerate
-- name    : GlobalTheory.T.trace_pairing_nondegenerate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:58:41.952999+00:00
-- url     : https://prove2.me/theorems/dc8e5b08-1b21-57f9-96c3-9b6d33c11ba2
-- title:
--   T: trace pairing nondegenerate
-- statement:
--   The T construction uses the trace pairing nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TracePairingNondegenerateStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TracePairingNondegenerateStatement.lean#L13-L14

import Mathlib
import Definitions.hex_a6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TracePairingNondegenerate
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_e5.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TracePairingNondegenerateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trace_pairing_nondegenerate : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], (trP F κ).Nondegenerate := by sorry
