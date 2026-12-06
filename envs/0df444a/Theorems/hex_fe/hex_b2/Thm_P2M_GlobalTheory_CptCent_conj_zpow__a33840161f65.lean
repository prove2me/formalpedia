-- Prove2me | Theorems.hex_fe.hex_b2.Thm_P2M_GlobalTheory_CptCent_conj_zpow__a33840161f65
-- name    : P2M_GlobalTheory_CptCent_conj_zpow__a33840161f65
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:24.974917+00:00
-- url     : https://prove2.me/theorems/feb23dee-7e52-566f-9b1b-b23450dbbd34
-- title:
--   P2 M Global Theory Cpt Cent conj zpow  a33840161f65: P2 M Global Theory Cpt Cent conj zpow  a33840161f65
-- statement:
--   The P2 M Global Theory Cpt Cent conj zpow  a33840161f65 construction uses the P2 M Global Theory Cpt Cent conj zpow  a33840161f65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerLeConjIntegralUnitary.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerLeConjIntegralUnitary.lean#L30-L32

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_bc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjZpowersEntriesValuedBoundedOfCompactClosureStatement
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegralOfCommuteSeparableReductionStatement
import Definitions.hex_9d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerLeConjIntegralUnitary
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
noncomputable section
open GlobalTheory GlobalTheory.CptCent

theorem P2M_GlobalTheory_CptCent_conj_zpow__a33840161f65 {G : Type} [Group G] (g t : G) (k : ℤ) : (g⁻¹ * t * g) ^ k = g⁻¹ * t ^ k * g := by sorry

alias «GlobalTheory».«CptCent».«conj_zpow'» := P2M_GlobalTheory_CptCent_conj_zpow__a33840161f65
