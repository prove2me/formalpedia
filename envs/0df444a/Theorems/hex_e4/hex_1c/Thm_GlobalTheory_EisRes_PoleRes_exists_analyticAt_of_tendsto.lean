-- Prove2me | Theorems.hex_e4.hex_1c.Thm_GlobalTheory_EisRes_PoleRes_exists_analyticAt_of_tendsto
-- name    : GlobalTheory.EisRes.PoleRes.exists_analyticAt_of_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:41:47.633295+00:00
-- url     : https://prove2.me/theorems/e41c764a-6616-53ec-9700-96a24db95f7b
-- title:
--   Pole Res: exists analytic At of tendsto
-- statement:
--   The Pole Res construction uses the exists analytic At of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoleResOfPrint.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoleResOfPrint.lean#L18-L42

import Mathlib
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_a5.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningConstEq
import Definitions.hex_d0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoConstTerm
import Definitions.hex_5e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinDerivativeBoundSetting
import Definitions.hex_7c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoleResOfPrint
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRes GlobalTheory.EisRes.PoleRes

theorem GlobalTheory.EisRes.PoleRes.exists_analyticAt_of_tendsto {f : ℂ → ℂ} {z₀ R : ℂ} {S : Set ℂ} (hf : MeromorphicAt f z₀) (hS : z₀ ∉ S)
    [(𝓝[S] z₀).NeBot] (hR : R ≠ 0) (hlim : Tendsto f (𝓝[S] z₀) (𝓝 R)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = R ∧ ∀ᶠ z in 𝓝[≠] z₀, f z = g z := by sorry
