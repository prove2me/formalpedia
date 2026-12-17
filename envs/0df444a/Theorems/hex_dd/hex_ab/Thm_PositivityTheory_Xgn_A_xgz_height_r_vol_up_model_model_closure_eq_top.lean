-- Prove2me | Theorems.hex_dd.hex_ab.Thm_PositivityTheory_Xgn_A_xgz_height_r_vol_up_model_model_closure_eq_top
-- name    : PositivityTheory.Xgn.A_xgz_height_r_vol_up_model_model.closure_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:29:11.152159+00:00
-- url     : https://prove2.me/theorems/ddab45ba-237e-5db9-88dd-4ff0073c0b95
-- title:
--   A xgz height r vol up model model: closure eq top
-- statement:
--   The A xgz height r vol up model model construction uses the closure eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzHeightRVolUpModelModel.lean#L29-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzHeightRVolUpModelModel.lean#L29-L57

import Mathlib
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulIsIntegralChart
import Definitions.hex_6a.hex_5d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzHeightRVolUpModelModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_17.hex_89.Thm_GlobalTheory_AbLaw_VeryAmplePull_closure_eq_top
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_c3.hex_46.Thm_GlobalTheory_ZH_RatModel_ProjChart_closure_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_xgz_height_r_vol_up_model_model

theorem PositivityTheory.Xgn.A_xgz_height_r_vol_up_model_model.closure_eq_top {K V Ω : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
    (ev : V →ₗ[K] Ω) {m : ℕ} (t : Fin m → Ω)
    (ht : ∀ v, ∃ c : Fin m → K, ev v = ∑ k, algebraMap K Ω (c k) * t k) (i : Fin m) (hi : t i ≠ 0)
    (hr : IntermediateField.adjoin K {a : Ω | ∃ v w, a = ev v / ev w} = ⊤) :
    Subfield.closure (Set.range (algebraMap (𝓞 K) Ω) ∪ {x | ∃ i j, x = t j / t i}) = ⊤ := by sorry
