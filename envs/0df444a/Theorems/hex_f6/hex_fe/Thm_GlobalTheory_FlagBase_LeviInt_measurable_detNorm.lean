-- Prove2me | Theorems.hex_f6.hex_fe.Thm_GlobalTheory_FlagBase_LeviInt_measurable_detNorm
-- name    : GlobalTheory.FlagBase.LeviInt.measurable_detNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:45.362624+00:00
-- url     : https://prove2.me/theorems/f6fe582d-ede1-5251-9758-02a9ff028e17
-- title:
--   Levi Int: measurable det Norm
-- statement:
--   The Levi Int construction uses the measurable det Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeviFactorIntegralModIntegralPointsLe.lean#L212-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeviFactorIntegralModIntegralPointsLe.lean#L212-L218

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_DetSlab_measurable_detNorm
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.FlagBase.LeviInt.measurable_detNorm : Measurable (detNorm E j) := by sorry
