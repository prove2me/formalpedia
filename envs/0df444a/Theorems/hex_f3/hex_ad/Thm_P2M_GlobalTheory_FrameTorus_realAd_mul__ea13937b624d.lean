-- Prove2me | Theorems.hex_f3.hex_ad.Thm_P2M_GlobalTheory_FrameTorus_realAd_mul__ea13937b624d
-- name    : P2M_GlobalTheory_FrameTorus_realAd_mul__ea13937b624d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:50.566326+00:00
-- url     : https://prove2.me/theorems/f3ad68f7-86b5-557a-a019-2cdb0cedb126
-- title:
--   P2 M Global Theory Frame Torus real Ad mul  ea13937b624d: P2 M Global Theory Frame Torus real Ad mul  ea13937b624d
-- statement:
--   The P2 M Global Theory Frame Torus real Ad mul  ea13937b624d construction uses the P2 M Global Theory Frame Torus real Ad mul  ea13937b624d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTorusElementExists.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTorusElementExists.lean#L77-L83

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_44.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreRest
import Definitions.hex_d8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagKey
import Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTorusElementExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.FrameTorus
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_FrameTorus_realAd_mul__ea13937b624d (a b : ℝ) : realAd F a * realAd F b = realAd F (a * b) := by sorry

alias «GlobalTheory».«FrameTorus».«realAd_mul'» := P2M_GlobalTheory_FrameTorus_realAd_mul__ea13937b624d
