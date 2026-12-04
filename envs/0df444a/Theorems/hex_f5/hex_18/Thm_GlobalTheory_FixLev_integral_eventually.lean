-- Prove2me | Theorems.hex_f5.hex_18.Thm_GlobalTheory_FixLev_integral_eventually
-- name    : GlobalTheory.FixLev.integral_eventually
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:13:59.038987+00:00
-- url     : https://prove2.me/theorems/f51893c9-8afc-5032-9e34-0775a85011a3
-- title:
--   Fix Lev: integral eventually
-- statement:
--   The Fix Lev construction uses the integral eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfFixedVectorsAdelicLevelNeBotOfLocalLevel.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfFixedVectorsAdelicLevelNeBotOfLocalLevel.lean#L26-L36

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ae.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointCutToFibreUnionStatement
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOpenNhdOneOfIntegralEqOneOnFinsetStatement
import Definitions.hex_9b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfFixedVectorsAdelicLevelNeBotOfLocalLevel
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FixLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.FixLev.integral_eventually (g : UA E n) : ∀ᶠ v in cofinite, ∀ i j : Fin n,
    (cLoc v g) i j ∈ v.adicCompletionIntegers E ∧ (cLoc v g)⁻¹ i j ∈ v.adicCompletionIntegers E := by sorry
