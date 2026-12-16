-- Prove2me | Theorems.hex_ea.hex_a6.Thm_GlobalTheory_SeeSaw_TwLev_GlueApprox_glue_approx
-- name    : GlobalTheory.SeeSaw.TwLev.GlueApprox.glue_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:35:38.585169+00:00
-- url     : https://prove2.me/theorems/eaa65a4c-8be4-5ffd-92dd-39e27d741a21
-- title:
--   Glue Approx: glue approx
-- statement:
--   The Glue Approx construction uses the glue approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRationalAtPrimesUnitaryCongruentOne.lean#L96-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRationalAtPrimesUnitaryCongruentOne.lean#L96-L211

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_88.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalAtPrimesUnitaryCongruentOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev GlobalTheory.SeeSaw.TwLev.GlueApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] (hc : CMData F E)
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.SeeSaw.TwLev.GlueApprox.glue_approx {Q : Finset (HeightOneSpectrum (𝓞 E))} (hQ : ∀ P ∈ Q, conjPrime₂ P ∉ Q) (m : ℕ) (hm : 0 < m)
    (hmQ : ∀ P ∈ Q, ((m : ℕ) : 𝓞 E) ∈ P.asIdeal) {z : GL (Fin n) (AfE F E)} (hz : z ∈ UAd hc n)
    (hzS : ∀ w i j, Valued.v (adAt F w (((z⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1) :
    ∃ g : GL (Fin n) (AfE F E), g ∈ UAd hc n ∧ g ∈ RatAt Q ∧ ColAd.CongOne ((m : ℕ) : 𝓞 E) (z⁻¹ * g) ∧
      ColAd.CongOne ((m : ℕ) : 𝓞 E) (z⁻¹ * g)⁻¹ := by sorry
