-- Prove2me | Theorems.hex_ff.hex_37.Thm_GlobalTheory_CuspAlgComparison_tau_sqrt
-- name    : GlobalTheory.CuspAlgComparison.tau_sqrt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:36:46.537288+00:00
-- url     : https://prove2.me/theorems/ff377b16-1dea-546a-ab46-1f2d835261f9
-- title:
--   Cusp Alg Comparison: tau sqrt
-- statement:
--   The Cusp Alg Comparison construction uses the tau sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HermPartIsHermitian.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HermPartIsHermitian.lean#L21-L22

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HermPartIsHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspAlgComparison
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open Matrix hiding vec
open scoped ComplexOrder
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.CuspAlgComparison.tau_sqrt (τ : Pl R) : tau H τ H.sqrtMinusD = Complex.I * (Real.sqrt H.d : ℂ) := by sorry
