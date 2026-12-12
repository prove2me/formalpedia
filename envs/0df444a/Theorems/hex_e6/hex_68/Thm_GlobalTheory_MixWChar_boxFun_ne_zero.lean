-- Prove2me | Theorems.hex_e6.hex_68.Thm_GlobalTheory_MixWChar_boxFun_ne_zero
-- name    : GlobalTheory.MixWChar.boxFun_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:33:22.681689+00:00
-- url     : https://prove2.me/theorems/e668a855-1887-5c24-bd33-4a33635e700e
-- title:
--   Mix WChar: box Fun ne zero
-- statement:
--   The Mix WChar construction uses the box Fun ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairTransfer.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairTransfer.lean#L38-L45

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElementStatement
import Definitions.hex_2c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionStatement
import Definitions.hex_0a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairThirdStatement
import Definitions.hex_d3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairFourthStatement
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductSchwartzAdelicStatement
import Definitions.hex_02.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairTransfer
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixWChar

theorem GlobalTheory.MixWChar.boxFun_ne_zero {R κ κ' : Type} {φ₁ : (κ → R) → ℂ} {φ₂ : (κ' → R) → ℂ} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0) :
    boxFun φ₁ φ₂ ≠ 0 := by sorry
