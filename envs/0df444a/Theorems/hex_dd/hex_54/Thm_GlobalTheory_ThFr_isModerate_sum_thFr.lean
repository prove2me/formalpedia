-- Prove2me | Theorems.hex_dd.hex_54.Thm_GlobalTheory_ThFr_isModerate_sum_thFr
-- name    : GlobalTheory.ThFr.isModerate_sum_thFr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T11:18:04.072529+00:00
-- url     : https://prove2.me/theorems/dd54d271-6b67-5d6d-8be3-8716500444b9
-- title:
--   Th Fr: is Moderate sum th Fr
-- statement:
--   The Th Fr construction uses the is Moderate sum th Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FirstMinimumPrincipalTorusAtOrthonormalFrame.lean#L471-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FirstMinimumPrincipalTorusAtOrthonormalFrame.lean#L471-L483

import Mathlib
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeL2PrincipalTorus
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv GT lat Hf)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {g : ℕ}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
variable {q0 : ℕ} (hr : X.p0 + q0 = r) {n : ℕ} (a b : Fin n → Fin g → ℝ)
  {c : X.Ψ → Fin q0 → ℕ} {c' : X.Ψ → Fin X.p0 → ℕ} {P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}

theorem GlobalTheory.ThFr.isModerate_sum_thFr (hs : IsSympl X bas) (hn : Even n) {J : Type*} (s : Finset J) (t : J → ℂ)
    (a b : J → Fin n → Fin g → ℝ) {P : J → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}
    (hP : ∀ j ∈ s, P j ∈ Harm.rowHighest ℂ c c') :
    X.IsModerate (wtOf X hr c c' n)
      fun x => ∑ j ∈ s, t j * thFr X hr bas idx n (a j) (b j) (P j) x := by sorry
