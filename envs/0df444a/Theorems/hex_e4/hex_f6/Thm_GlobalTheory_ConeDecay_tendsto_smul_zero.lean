-- Prove2me | Theorems.hex_e4.hex_f6.Thm_GlobalTheory_ConeDecay_tendsto_smul_zero
-- name    : GlobalTheory.ConeDecay.tendsto_smul_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:15:55.655877+00:00
-- url     : https://prove2.me/theorems/e4f61de7-620c-5eaf-8907-287daf170022
-- title:
--   Cone Decay: tendsto smul zero
-- statement:
--   The Cone Decay construction uses the tendsto smul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleCompare.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleCompare.lean#L33-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitContinuousStatement
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenStabilizerIntegralStatement
import Definitions.hex_cf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleStabilizerStatement
import Definitions.hex_8d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompare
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeDecay
open GlobalTheory.HeisSchA GlobalTheory.XTermDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeDecay.tendsto_smul_zero {κ : Type} [Fintype κ] (f : ℕ → SInf F κ)
    (hf : ∀ p : Seminorm ℂ (SInf F κ), Continuous p → ∃ C : ℝ, ∀ t, p (f t) ≤ C) :
    Tendsto (fun k : ℕ => (((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) • f k) atTop (𝓝 0) := by sorry
