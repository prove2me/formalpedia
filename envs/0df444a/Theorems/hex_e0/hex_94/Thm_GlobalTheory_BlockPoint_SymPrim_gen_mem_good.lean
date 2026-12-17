-- Prove2me | Theorems.hex_e0.hex_94.Thm_GlobalTheory_BlockPoint_SymPrim_gen_mem_good
-- name    : GlobalTheory.BlockPoint.SymPrim.gen_mem_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:36:51.158964+00:00
-- url     : https://prove2.me/theorems/e09452cf-84af-5580-805d-f69d6c3faadc
-- title:
--   Sym Prim: gen mem good
-- statement:
--   The Sym Prim construction uses the gen mem good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L141-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L141-L163

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_2c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneous
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SymPrim
variable {κ : Type} [DecidableEq κ]

theorem GlobalTheory.BlockPoint.SymPrim.gen_mem_good (x y : κ) (hxy : x ≠ y) (φ ψ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) (N : ℕ)
    (h : ∀ (k d : ℕ) (M : MvPolynomial κ ℝ), M.IsHomogeneous d → 2 * k + d = N →
      φ ((X y - X x) ^ (2 * k) * mid x y M) = 1 / (2 * (2 * (k : ℝ) + 1)) * ψ ((X y - X x) ^ (2 * k + 1) * mid x y M))
    (k d : ℕ) (M : MvPolynomial κ ℝ) (hM : M.IsHomogeneous d) (hkd : 2 * k + d = N) :
    (X y - X x) ^ (2 * k) * mid x y M ∈ good x y φ ψ N := by sorry
