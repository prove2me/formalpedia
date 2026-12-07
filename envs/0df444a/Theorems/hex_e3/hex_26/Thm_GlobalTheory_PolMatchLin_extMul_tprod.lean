-- Prove2me | Theorems.hex_e3.hex_26.Thm_GlobalTheory_PolMatchLin_extMul_tprod
-- name    : GlobalTheory.PolMatchLin.extMul_tprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:52.417781+00:00
-- url     : https://prove2.me/theorems/e3268925-0043-5bc5-8c97-20a8fccfa0c9
-- title:
--   Pol Match Lin: ext Mul tprod
-- statement:
--   The Pol Match Lin construction uses the ext Mul tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolMatchLinearCombination.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolMatchLinearCombination.lean#L60-L70

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchLinearCombination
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
open GlobalTheory GlobalTheory.PolMatchLin

theorem GlobalTheory.PolMatchLin.extMul_tprod {ι : Type} (M : ι → Type) [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
    (S T : Finset ι) (h : S ⊆ T) (z : ∀ v, M v) (u : ∀ v, M v) (hu : ∀ v ∈ T, v ∉ S → u v = z v) :
    PiTensorProduct.lift (extMul M S T h z) (PiTensorProduct.tprod ℂ fun v : S => u v) =
      PiTensorProduct.tprod ℂ fun v : T => u v := by sorry
