-- Prove2me | Theorems.hex_e5.hex_71.Thm_GlobalTheory_SUVolLower_zeta_le_two
-- name    : GlobalTheory.SUVolLower.zeta_le_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:22:27.80434+00:00
-- url     : https://prove2.me/theorems/e571ef56-79a7-5283-b093-871247f9a6d7
-- title:
--   SUVol Lower: zeta le two
-- statement:
--   The SUVol Lower construction uses the zeta le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryVolumeFamily.lean#L102-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryVolumeFamily.lean#L102-L116

import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLieBasis
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_9a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCmTypeProductSq
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormTraceFormDetIndexStatement
import Definitions.hex_70.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeDualIndex
import Definitions.hex_2c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBound
import Definitions.hex_10.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDiagonalSignatureTracelessBasisStatement
import Definitions.hex_74.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodLocalVolumeFactorLeZetaStatement
import Definitions.hex_cc.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryVolumeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SUVolLower
open IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol
open scoped ENNReal

theorem GlobalTheory.SUVolLower.zeta_le_two (i : ℕ) (hi : 2 ≤ i) : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ i ≤ 2 := by sorry
