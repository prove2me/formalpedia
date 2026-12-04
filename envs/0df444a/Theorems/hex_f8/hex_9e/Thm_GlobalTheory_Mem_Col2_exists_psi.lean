-- Prove2me | Theorems.hex_f8.hex_9e.Thm_GlobalTheory_Mem_Col2_exists_psi
-- name    : GlobalTheory.Mem.Col2.exists_psi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:17:50.237328+00:00
-- url     : https://prove2.me/theorems/f89e85f3-54e0-59df-a91e-146ccb3c091f
-- title:
--   Col2: exists psi
-- statement:
--   The Col2 construction uses the exists psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharLocalEqInvTypeCharacter.lean#L43-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharLocalEqInvTypeCharacter.lean#L43-L99

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
variable {E K : Type} [Field E] [NumberField E] [Field K]

theorem GlobalTheory.Mem.Col2.exists_psi (σ : K →+* ℂ) {P : HeightOneSpectrum (𝓞 E)} (hP : DegOneUnram P) {D : ℕ} (hD : 1 ≤ D) {xi : E}
    (hxi : IntAt P xi) (hxi' : redP P xi ≠ 0) {ω : K}
    (hω : σ ω = Complex.exp (2 * Real.pi * Complex.I / ((qOf P ^ D : ℕ) : ℂ))) :
    ∃ ψ : E → K,
      (∀ x y : E, IntAt P ((qOf P : E) ^ D * x) → IntAt P ((qOf P : E) ^ D * y) → ψ (x + y) = ψ x * ψ y) ∧
      (∀ x : E, IntAt P x → ψ x = 1) ∧ ψ ((qOf P : E)⁻¹) ≠ 1 ∧
      ∀ (a : E) (b : ℤ), IntAt P (xi * a - (b : E) / (qOf P : E) ^ D) →
        σ (ψ a) = Complex.exp (2 * Real.pi * Complex.I * b / (qOf P : ℂ) ^ D) := by sorry
