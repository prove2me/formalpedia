-- Prove2me | Theorems.hex_e0.hex_a0.Thm_GlobalTheory_isLocGen_pow_div_pow
-- name    : GlobalTheory.isLocGen_pow_div_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:37:00.886873+00:00
-- url     : https://prove2.me/theorems/e0a0ff5b-88a3-512d-8c8b-3b82435693a3
-- title:
--   Global Theory: is Loc Gen pow div pow
-- statement:
--   The Global Theory construction uses the is Loc Gen pow div pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ThetaLineDualDegreeOfKeyFormulaPowerForm.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ThetaLineDualDegreeOfKeyFormulaPowerForm.lean#L14-L29

import Mathlib
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_48.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory

theorem GlobalTheory.isLocGen_pow_div_pow {K : Type} [Field K] [NumberField K] {p : HeightOneSpectrum (𝓞 K)} {ca cd : K}
    {A B : FractionalIdeal (𝓞 K)⁰ K} (m n : ℕ) (hA : A ≠ 0) (hB : B ≠ 0) (ha : IsLocGen p ca A) (hb : IsLocGen p cd B) :
    IsLocGen p (ca ^ m / cd ^ n) (A ^ m * (B ^ n)⁻¹) := by sorry
