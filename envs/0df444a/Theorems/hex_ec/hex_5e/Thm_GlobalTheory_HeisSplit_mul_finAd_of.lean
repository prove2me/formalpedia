-- Prove2me | Theorems.hex_ec.hex_5e.Thm_GlobalTheory_HeisSplit_mul_finAd_of
-- name    : GlobalTheory.HeisSplit.mul_finAd_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:44:35.147242+00:00
-- url     : https://prove2.me/theorems/ec5e1f15-41c1-502a-a0ca-d99a31421a4d
-- title:
--   Heis Split: mul fin Ad of
-- statement:
--   The Heis Split construction uses the mul fin Ad of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergRhoSplitArchimedeanFinite.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergRhoSplitArchimedeanFinite.lean#L45-L51

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergRhoSplitArchimedeanFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.HeisSplit
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.HeisSplit.mul_finAd_of (t : AF F) (ht : evI F t = 0) : t * finAd F 1 = t := by sorry
