-- Prove2me | Theorems.hex_f2.hex_34.Thm_GlobalTheory_LocalLelong_delAt_mul_dbarAt
-- name    : GlobalTheory.LocalLelong.delAt_mul_dbarAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:22:00.840778+00:00
-- url     : https://prove2.me/theorems/f234ac1d-38cb-532c-8d43-e6b57526a193
-- title:
--   Local Lelong: del At mul dbar At
-- statement:
--   The Local Lelong construction uses the del At mul dbar At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoFlagsSineSquaredIdentity.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoFlagsSineSquaredIdentity.lean#L70-L82

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_1b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoFlagRationalSections
import Definitions.hex_ba.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIsometricEq
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocal
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoFlagsSineSquaredIdentity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocalLelong
open Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.HermFrame (kappa)
variable {n : ℕ}

theorem GlobalTheory.LocalLelong.delAt_mul_dbarAt {F φ₁ φ₀ : V n → ℝ} {g : V n → ℂ} {z : V n} (hg : ContDiffAt ℂ 2 g z)
    (h₁ : ContDiffAt ℝ 2 φ₁ z) (h₀ : ContDiffAt ℝ 2 φ₀ z)
    (e : F =ᶠ[𝓝 z] fun u => ‖g u‖ ^ 2 * Real.exp (-(φ₁ u - φ₀ u))) :
    kappa • (delAt (fun x => algebraMap ℂ (Alt n) (F x)) z * dbarAt (fun x => algebraMap ℂ (Alt n) (F x)) z) =
      algebraMap ℂ (Alt n) (F z) * (kappa • delAt (dbarAt fun x => algebraMap ℂ (Alt n) (F x)) z +
        algebraMap ℂ (Alt n) (F z) * ((ofValues (HermFrame.ddc φ₁ z) : Alt n) - ofValues (HermFrame.ddc φ₀ z))) := by sorry
