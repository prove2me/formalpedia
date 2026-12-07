-- Prove2me | Theorems.hex_df.hex_25.Thm_GlobalTheory_LatIntegral_param
-- name    : GlobalTheory.LatIntegral.param
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:27:58.204164+00:00
-- url     : https://prove2.me/theorems/df252e9d-bfc8-50d3-99e4-272239c55073
-- title:
--   Lat Integral: param
-- statement:
--   The Lat Integral construction uses the param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeAtPlaceIntegralAlmostAll.lean#L58-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeAtPlaceIntegralAlmostAll.lean#L58-L94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyTwoNotMem
import Definitions.hex_37.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
import Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeAtPlaceIntegralAlmostAll
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LatIntegral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LatIntegral.param {n d : ℕ} (X : Spc F E n) (Y : Spc F E d) (v : Pl F) {kx ky : ℕ} (ex : Fin kx → Fin n → E)
    (fy : Fin ky → Fin d → E) (hex : Submodule.span ℤ (Set.range ex) = X.L.restrictScalars ℤ)
    (hfy : Submodule.span ℤ (Set.range fy) = Y.L.restrictScalars ℤ) (γ : Matrix (Fin n) (Fin d) (AE F E)) :
    γ ∈ latAtV X Y v ↔ ∃ a : Fin kx × Fin ky → v.adicCompletionIntegers F,
      γ = ∑ m, GlobalTheory.EmbChart.atPlace v (a m : Fv F v) • incM F (Matrix.vecMulVec (ex m.1) (fy m.2)) := by sorry
