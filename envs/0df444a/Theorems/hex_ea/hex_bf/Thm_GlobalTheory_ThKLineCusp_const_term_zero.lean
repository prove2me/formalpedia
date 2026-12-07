-- Prove2me | Theorems.hex_ea.hex_bf.Thm_GlobalTheory_ThKLineCusp_const_term_zero
-- name    : GlobalTheory.ThKLineCusp.const_term_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:43.289303+00:00
-- url     : https://prove2.me/theorems/eabf7fc4-3687-5ebf-a90f-473b47c907bd
-- title:
--   Th KLine Cusp: const term zero
-- statement:
--   The Th KLine Cusp construction uses the const term zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormYXNeZero.lean#L236-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormYXNeZero.lean#L236-L256

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormYXNeZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.ThKLineCusp

theorem GlobalTheory.ThKLineCusp.const_term_zero (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) {d d₁ : ℕ} (W : Spc F E d) (r s : ℕ) (hs : W.IsSkew σ B r s) (W₁ : Spc F E d₁) (H' : Plane E d d₁)
    (i₀ i₁ : ℕ) (hA : H'.IsAdapted σ B W W₁ i₀ i₁) (f : UA σ W.J → ℂ) (hf : GlobalTheory.ThKLiftCusp.IsCuspW W f) :
    IsCT H' f 0 := by sorry
