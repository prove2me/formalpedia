-- Prove2me | Theorems.hex_e3.hex_ab.Thm_GlobalTheory_BotLValue_charL_holValueAt_ne_zero
-- name    : GlobalTheory.BotLValue.charL_holValueAt_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:55.407522+00:00
-- url     : https://prove2.me/theorems/e3ab225a-aeab-5e33-9558-d41073450b12
-- title:
--   Bot LValue: char L hol Value At ne zero
-- statement:
--   The Bot LValue construction uses the char L hol Value At ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterUnramifiedExponent.lean#L159-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterUnramifiedExponent.lean#L159-L182

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankDiffLeHalfRank
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_10.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialHeckeLFunctionSquareEqPrimitive
import Definitions.hex_0c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHeckeLBoundedInVerticalStrips
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormDifferentEqProd
import Definitions.hex_05.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharIsUnitaryOfUnitaryInfinityType
import Definitions.hex_1c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedExponent
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BotLValue
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)

theorem GlobalTheory.BotLValue.charL_holValueAt_ne_zero : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (χ : Chr F E), IsHecke F E χ → ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ 0 →
    ∀ (k : InfinitePlace F → ℤ) (d : ℕ), HasExp B.emb χ k → (∀ w, (d : ℤ) < |k w|) → ∀ T : Finset (Pl F), UnrOff χ (T : Set (Pl F)) →
    (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → ¬ UnrAt χ w) → ∀ z : ℤ, -(d : ℤ) ≤ 2 * z →
      ∃ c : ℂ, c ≠ 0 ∧ GlobalTheory.Cont.HolValueAt (charL χ (T : Set (Pl F))) (z : ℂ) c := by sorry
