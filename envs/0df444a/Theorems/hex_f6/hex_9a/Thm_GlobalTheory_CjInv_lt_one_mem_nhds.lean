-- Prove2me | Theorems.hex_f6.hex_9a.Thm_GlobalTheory_CjInv_lt_one_mem_nhds
-- name    : GlobalTheory.CjInv.lt_one_mem_nhds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:14:32.632204+00:00
-- url     : https://prove2.me/theorems/f69addeb-4e54-5b90-86ea-248b19053bb3
-- title:
--   Cj Inv: lt one mem nhds
-- statement:
--   The Cj Inv construction uses the lt one mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugationInvolutiveValuationPreserving.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugationInvolutiveValuationPreserving.lean#L38-L40

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreserving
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
open Topology ValuativeRel
open GlobalTheory GlobalTheory.CjInv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E}

theorem GlobalTheory.CjInv.lt_one_mem_nhds : {y : w.adicCompletion E | Valued.v y < 1} ∈ 𝓝 (0 : w.adicCompletion E) := by sorry
