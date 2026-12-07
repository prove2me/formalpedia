-- Prove2me | Theorems.hex_e2.hex_4a.Thm_GlobalTheory_ConeFubini_iter_eq
-- name    : GlobalTheory.ConeFubini.iter_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:22:56.037345+00:00
-- url     : https://prove2.me/theorems/e24a7265-c1b0-5448-ad23-2461312f1ee2
-- title:
--   Cone Fubini: iter eq
-- statement:
--   The Cone Fubini construction uses the iter eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerEvalConfigFirst.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerEvalConfigFirst.lean#L16-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_60.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerEvalConfigFirst
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open GlobalTheory GlobalTheory.ConeFubini

theorem GlobalTheory.ConeFubini.iter_eq {K L Y : Type} [MeasurableSpace K] [MeasurableSpace L] [MeasurableSpace Y]
    (μK : Measure K) (μ : Measure L) (μY : Measure Y) [SFinite μK] [SFinite μ] [SFinite μY]
    (g : K → L → Y → ℂ) (hg : Integrable (fun p : K × (L × Y) => g p.1 p.2.1 p.2.2) (μK.prod (μ.prod μY))) :
    ∫ y, ∫ k, ∫ l, g k l y ∂μ ∂μK ∂μY = ∫ k, ∫ l, ∫ y, g k l y ∂μY ∂μ ∂μK := by sorry
