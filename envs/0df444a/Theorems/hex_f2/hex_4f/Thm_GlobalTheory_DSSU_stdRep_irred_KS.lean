-- Prove2me | Theorems.hex_f2.hex_4f.Thm_GlobalTheory_DSSU_stdRep_irred_KS
-- name    : GlobalTheory.DSSU.stdRep_irred_KS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:42:59.380977+00:00
-- url     : https://prove2.me/theorems/f24ff527-e0c7-530e-8b3a-f0c15756f235
-- title:
--   DSSU: std Rep irred KS
-- statement:
--   The DSSU construction uses the std Rep irred KS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L211-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L211-L231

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

theorem GlobalTheory.DSSU.stdRep_irred_KS (S : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))))
    (hS : Stable (KS (allPos (n + 1))) stdRep S) : S = ⊥ ∨ S = ⊤ := by sorry
