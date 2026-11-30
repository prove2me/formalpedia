-- Prove2me | Theorems.hex_ef.hex_d5.Thm_GlobalTheory_DSSU_exists_isHaarMeasure_SUJ
-- name    : GlobalTheory.DSSU.exists_isHaarMeasure_SUJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:10:11.891655+00:00
-- url     : https://prove2.me/theorems/efd5d352-916d-5688-aec9-5e35fc33a95e
-- title:
--   DSSU: exists is Haar Measure SUJ
-- statement:
--   The DSSU construction uses the exists is Haar Measure SUJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L189-L192

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DSSU
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [instance] Fam.nacg Fam.ips

theorem GlobalTheory.DSSU.exists_isHaarMeasure_SUJ (ε : Fin n → Bool) : ∃ μ : Measure (SUJ ε), μ.IsHaarMeasure := by sorry
