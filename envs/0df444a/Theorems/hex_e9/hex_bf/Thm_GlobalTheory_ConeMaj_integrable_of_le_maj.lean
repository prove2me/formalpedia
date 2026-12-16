-- Prove2me | Theorems.hex_e9.hex_bf.Thm_GlobalTheory_ConeMaj_integrable_of_le_maj
-- name    : GlobalTheory.ConeMaj.integrable_of_le_maj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:08:24.047542+00:00
-- url     : https://prove2.me/theorems/e9bf2cf0-f39e-5ca4-ac56-34bc925980f3
-- title:
--   Cone Maj: integrable of le maj
-- statement:
--   The Cone Maj construction uses the integrable of le maj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralIdentity.lean#L71-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralIdentity.lean#L71-L103

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_cf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleStabilizerStatement
import Definitions.hex_5b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompareStatement
import Definitions.hex_65.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralIdentity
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
open GlobalTheory GlobalTheory.ConeMaj
open GroundTheory.Global GroundTheory.Global.IdeleGroup
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ConeMaj.integrable_of_le_maj (μ : Measure (AE F E)ˣ) [μ.IsHaarMeasure] {U : Set (Fin (Module.finrank F E) → Af F)}
    (hU : IsCompact U) (g : (AE F E)ˣ → ℝ) (hgm : Measurable g) (hg0 : ∀ l, 0 ≤ g l) (C : ℕ → ℝ)
    (hC : ∀ N l, g l ≤ C N * (GlobalTheory.XTermMaj.maj F E N U (l : AE F E)).toReal) {s : ℝ} (hs : 1 < s) :
    Integrable (fun l => g l * (absE F E l : ℝ) ^ s) μ := by sorry
