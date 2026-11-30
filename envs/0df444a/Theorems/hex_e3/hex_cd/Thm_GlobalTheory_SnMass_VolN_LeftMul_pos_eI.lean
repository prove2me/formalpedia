-- Prove2me | Theorems.hex_e3.hex_cd.Thm_GlobalTheory_SnMass_VolN_LeftMul_pos_eI
-- name    : GlobalTheory.SnMass.VolN.LeftMul.pos_eI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:10:54.497359+00:00
-- url     : https://prove2.me/theorems/e3cd6d24-e6b7-47a8-83a9-a7558482557b
-- title:
--   Left Mul: pos e I
-- statement:
--   The Left Mul construction uses the pos e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentBlockEntriesMulOfHasFlagDepthAtLeast.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentBlockEntriesMulOfHasFlagDepthAtLeast.lean#L8-L12

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentBlockEntriesMulOfHasFlagDepthAtLeast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.LeftMul

theorem GlobalTheory.SnMass.VolN.LeftMul.pos_eI (k r : ℕ) (a : Fin r) : pos k r (eI k r a) = a.val := by sorry
