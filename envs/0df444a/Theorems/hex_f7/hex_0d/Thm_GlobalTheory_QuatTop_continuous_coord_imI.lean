-- Prove2me | Theorems.hex_f7.hex_0d.Thm_GlobalTheory_QuatTop_continuous_coord_imI
-- name    : GlobalTheory.QuatTop.continuous_coord_imI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:13:05.031047+00:00
-- url     : https://prove2.me/theorems/f70d8f9e-4237-5c2e-913b-a3bbc114f660
-- title:
--   Quat Top: continuous coord im I
-- statement:
--   The Quat Top construction uses the continuous coord im I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuaternionAlgebraTopologicalRing.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuaternionAlgebraTopologicalRing.lean#L15-L16

import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionAlgebraTopologicalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QuatTop
variable {R : Type} [CommRing R] [TopologicalSpace R] {a b : R}

theorem GlobalTheory.QuatTop.continuous_coord_imI : Continuous (fun x : ℍ[R, a, b] => x.imI) := by sorry
