-- Prove2me | Theorems.hex_fd.hex_5c.Thm_PositivityTheory_ThKG_Loc_Cone_lim_tw
-- name    : PositivityTheory.ThKG.Loc.Cone.lim_tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:38:32.702331+00:00
-- url     : https://prove2.me/theorems/fd5c68da-16d9-51e0-85c1-ad614baf9738
-- title:
--   Cone: lim tw
-- statement:
--   The Cone construction uses the lim tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/FubMain.lean#L42-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/FubMain.lean#L42-L66

import Definitions.hex_5a.hex_9f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubLoc
import Definitions.hex_b7.hex_f0.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubMain
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4b.hex_d6.Thm_GlobalTheory_Doubling_norm_npow
import Theorems.hex_d5.hex_2b.Thm_GlobalTheory_Doubling_npow_ne_zero
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_LFun_norm_npow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
open GlobalTheory.Doubling hiding npow norm_npow npow_ne_zero
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc id_lc id_sc id_borel
open Classical

theorem PositivityTheory.ThKG.Loc.Cone.lim_tw {ν : Chr F E} {z : ℕ} (hz : 2 ≤ z) (m : HeightOneSpectrum (𝓞 E) → ℤ) (S T₀ : Finset (Pl F))
    (hν : UnrOff ν (S : Set (Pl F))) (hm : ∀ w, w.under (𝓞 F) ∉ T₀ → m w = 0) :
    Tendsto (fun T : Finset (Pl F) => ∏ w ∈ ab ((T ∪ T₀) \ S), tw ν z (m w) w) atTop
      (𝓝 ((∏ w ∈ ab (T₀ \ S), ((val ν w : ℂ) * npow w (-(z : ℂ))) ^ m w) * charL ν (S : Set (Pl F)) (z : ℂ))) := by sorry
