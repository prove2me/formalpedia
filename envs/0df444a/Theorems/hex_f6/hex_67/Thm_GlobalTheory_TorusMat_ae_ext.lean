-- Prove2me | Theorems.hex_f6.hex_67.Thm_GlobalTheory_TorusMat_ae_ext
-- name    : GlobalTheory.TorusMat.ae_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:15:51.684041+00:00
-- url     : https://prove2.me/theorems/f6678c8e-4f6f-50e5-9b70-dcbfc8a927ce
-- title:
--   Torus Mat: ae ext
-- statement:
--   The Torus Mat construction uses the ae ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusElementActsOnFrameColumns.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusElementActsOnFrameColumns.lean#L36-L49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementActsOnFrameColumns
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TorusMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TorusMat.ae_ext {σ : E →ₐ[F] E} (h : IsCMExt F E σ) {x y : AE F E}
    (hf : Algebra.TensorProduct.map (sndA F) (AlgHom.id F E) x =
      Algebra.TensorProduct.map (sndA F) (AlgHom.id F E) y)
    (hi : ∀ (w : InfinitePlace F) (τ : EmbOver E w), piInf τ x = piInf τ y) : x = y := by sorry
