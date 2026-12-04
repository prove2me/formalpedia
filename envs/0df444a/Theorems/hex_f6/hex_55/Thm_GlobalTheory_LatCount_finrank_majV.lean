-- Prove2me | Theorems.hex_f6.hex_55.Thm_GlobalTheory_LatCount_finrank_majV
-- name    : GlobalTheory.LatCount.finrank_majV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:29:25.049783+00:00
-- url     : https://prove2.me/theorems/f6557611-e8b5-550c-a5b8-bbd770db7897
-- title:
--   Lat Count: finrank maj V
-- statement:
--   The Lat Count construction uses the finrank maj V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSelfDualLatticeBoundedMajorantLe.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSelfDualLatticeBoundedMajorantLe.lean#L106-L110

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_a2.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSelfDualLatticeBoundedMajorantLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LatCount
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x : Frame X.Ψ r)

theorem GlobalTheory.LatCount.finrank_majV : Module.finrank ℝ (MajV X x) = 2 * fdeg E * r := by sorry
