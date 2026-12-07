-- Prove2me | Theorems.hex_e3.hex_e7.Thm_GlobalTheory_CtTypGlob_exists_log_norm
-- name    : GlobalTheory.CtTypGlob.exists_log_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:41:22.010925+00:00
-- url     : https://prove2.me/theorems/e3e7147b-0a47-58e9-bc7f-9c1036dd5baf
-- title:
--   Ct Typ Glob: exists log norm
-- statement:
--   The Ct Typ Glob construction uses the exists log norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterUnramifiedAtGoodPlaces.lean#L102-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterUnramifiedAtGoodPlaces.lean#L102-L113

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOneStatement
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOneStatement
import Definitions.hex_04.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedAtGoodPlaces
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CtTypGlob
open GlobalTheory.IdeleLogHom GlobalTheory.CtTyp GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CtTypGlob.exists_log_norm (χ : (AE F E)ˣ →* ℂˣ) (hc : Continuous fun t => ((χ t : ℂˣ) : ℂ))
    (hE : ∀ x : Eˣ, χ (Units.map (inclR (F := F) (AF F)).toMonoidHom x) = 1) :
    ∃ s : ℝ, ∀ t, Real.log ‖((χ t : ℂˣ) : ℂ)‖ = s * Real.log (absE F E t : ℝ) := by sorry
