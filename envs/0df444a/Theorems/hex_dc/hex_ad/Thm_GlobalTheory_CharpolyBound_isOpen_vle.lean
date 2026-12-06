-- Prove2me | Theorems.hex_dc.hex_ad.Thm_GlobalTheory_CharpolyBound_isOpen_vle
-- name    : GlobalTheory.CharpolyBound.isOpen_vle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:53:19.901487+00:00
-- url     : https://prove2.me/theorems/dcad9f49-31a6-563f-99dc-4c646858b912
-- title:
--   Charpoly Bound: is Open vle
-- statement:
--   The Charpoly Bound construction uses the is Open vle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyCoeffsValuedBoundedOnCompactGL.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyCoeffsValuedBoundedOnCompactGL.lean#L24-L34

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_63.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffsValuedBoundedOnCompactGL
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
open GlobalTheory GlobalTheory.CharpolyBound
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CharpolyBound.isOpen_vle (w : Pl E) (m : ℤ) : IsOpen {y : w.adicCompletion E | Valued.v y ≤ WithZero.exp m} := by sorry
