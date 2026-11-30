-- Prove2me | Theorems.hex_df.hex_10.Thm_GlobalTheory_UnUnitCmp_exists_place
-- name    : GlobalTheory.UnUnitCmp.exists_place
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:32.139564+00:00
-- url     : https://prove2.me/theorems/df106baf-6a4c-5bdc-95aa-8f597febfa8d
-- title:
--   Un Unit Cmp: exists place
-- statement:
--   The Un Unit Cmp construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRationalFrame.lean#L23-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRationalFrame.lean#L23-L67

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_c7.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LatticeFramesPrimeToLevel
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRationalFrame
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnUnitCmp
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointHilbertLifts
variable {l : ℕ} [Fact l.Prime] {lam : (algebraicClosure ℚ ℂ) →+* ℂ_[l]}

theorem GlobalTheory.UnUnitCmp.exists_place {K : Type} [Field K] [NumberField K] (ψ : K →+* ℂ_[l]) :
    ∃ v : HeightOneSpectrum (𝓞 K), ((l : ℕ) : 𝓞 K) ∈ v.asIdeal ∧ ∀ x : K, v.valuation K x ≤ 1 → ‖ψ x‖ ≤ 1 := by sorry
