-- Prove2me | Theorems.hex_e1.hex_17.Thm_GlobalTheory_FlagEmb_GradedNorm_sInf_mul_norm_plk
-- name    : GlobalTheory.FlagEmb.GradedNorm.sInf_mul_norm_plk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:27.599098+00:00
-- url     : https://prove2.me/theorems/e11705f6-e72f-5a94-8ce3-772f1e83e7ec
-- title:
--   Graded Norm: s Inf mul norm plk
-- statement:
--   The Graded Norm construction uses the s Inf mul norm plk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SInfMulNormPlk.lean#L78-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SInfMulNormPlk.lean#L78-L126

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.GradedNorm
open Matrix

theorem GlobalTheory.FlagEmb.GradedNorm.sInf_mul_norm_plk : ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (M n : ℕ) (c : Fin n → Fin (M + 1) → C) (i : Fin n) (q₀ : Fin (plN M i + 1)) (q₁ : Fin (plN M (i + 1) + 1)), plk c id ≠ 0 → (∀ q, ‖plk c (Fin.castLE i.2.le) q‖ ≤ ‖plk c (Fin.castLE i.2.le) q₀‖) → (∀ q, ‖plk c (Fin.castLE (Nat.succ_le_of_lt i.2)) q‖ ≤ ‖plk c (Fin.castLE (Nat.succ_le_of_lt i.2)) q₁‖) → sInf {r : ℝ | ∃ cf : Fin n → C, cf i ≠ 0 ∧ (∀ k, i < k → cf k = 0) ∧ (∀ s, ‖(∑ j, cf j • c j) s‖ ≤ 1) ∧ r = ‖cf i‖⁻¹} * ‖plk c (Fin.castLE i.2.le) q₀‖ = ‖plk c (Fin.castLE (Nat.succ_le_of_lt i.2)) q₁‖ := by sorry
