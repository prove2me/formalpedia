-- Prove2me | Theorems.hex_e6.hex_cb.Thm_GlobalTheory_RSThetaLow_tsum_rsPsi_eq_tsum_ne_zero
-- name    : GlobalTheory.RSThetaLow.tsum_rsPsi_eq_tsum_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:28:49.895741+00:00
-- url     : https://prove2.me/theorems/e6cb0e84-c1e2-5373-940c-cf5cd6388b7e
-- title:
--   RSTheta Low: tsum rs Psi eq tsum ne zero
-- statement:
--   The RSTheta Low construction uses the tsum rs Psi eq tsum ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumRsPsiEqTsumNeZero.lean#L161-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumRsPsiEqTsumNeZero.lean#L161-L168

import Mathlib
import Definitions.hex_fa.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableInfMeasure
import Definitions.hex_65.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnAbsDetRpowLeOneFundamentalDomainStatement
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamilyStatement
import Definitions.hex_a2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableNonzeroRationalVectorLeShortestVectorStatement
import Definitions.hex_ae.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinIntegralRapidDecayEntireOfLeOneStatement
import Definitions.hex_82.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumRsPsiEqTsumNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
open GlobalTheory.RSTheta GlobalTheory.ShortVecDecay GlobalTheory.Petersson GlobalTheory.CuspQuot Topology GroundTheory.Automorphic.GJMatrix
open GlobalTheory GlobalTheory.RSThetaLow
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ℓ : Fin a} {Φ : (Fin a → Cinf E) → ℂ} (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin a → Af E)
variable {π π' : CuspSub E a} {φ φ' : Sm E a}

theorem GlobalTheory.RSThetaLow.tsum_rsPsi_eq_tsum_ne_zero (φ φ' : GA E a → ℂ) (hs : tsupport Φ ⊆ rowSet E ℓ) (g : GA E a) :
    ∑' ξ : {ξ : Fin a → E // ξ ≠ 0}, rsPsi ℓ φ φ' Φ J η g ((fun j => algebraMap E (Ad E) (ξ.1 j)) ᵥ* g.val) =
      ∑' ξ : Fin a → E, rsPsi ℓ φ φ' Φ J η g ((fun j => algebraMap E (Ad E) (ξ j)) ᵥ* g.val) := by sorry
