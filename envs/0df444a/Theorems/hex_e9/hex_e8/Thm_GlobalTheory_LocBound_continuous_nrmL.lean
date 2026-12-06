-- Prove2me | Theorems.hex_e9.hex_e8.Thm_GlobalTheory_LocBound_continuous_nrmL
-- name    : GlobalTheory.LocBound.continuous_nrmL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:47:45.785477+00:00
-- url     : https://prove2.me/theorems/e9e851fe-c6b7-563c-a066-4add45a0a182
-- title:
--   Loc Bound: continuous nrm L
-- statement:
--   The Loc Bound construction uses the continuous nrm L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSetCharPolyCoeffBounded.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSetCharPolyCoeffBounded.lean#L23-L29

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_21.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSetCharPolyCoeffBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.LocBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.LocBound.continuous_nrmL (n : ℕ) (w : Pl E) : Continuous (nrmL n w) := by sorry
