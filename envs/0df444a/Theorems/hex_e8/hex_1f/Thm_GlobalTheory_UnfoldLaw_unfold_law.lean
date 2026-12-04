-- Prove2me | Theorems.hex_e8.hex_1f.Thm_GlobalTheory_UnfoldLaw_unfold_law
-- name    : GlobalTheory.UnfoldLaw.unfold_law
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:55:12.574434+00:00
-- url     : https://prove2.me/theorems/e81ff9a9-032b-5200-955a-03030588f1fb
-- title:
--   Unfold Law: unfold law
-- statement:
--   The Unfold Law construction uses the unfold law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacterArgumentFirstParabolicShift.lean#L176-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacterArgumentFirstParabolicShift.lean#L176-L269

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_57.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingCharacterArgumentCompUnipotentRadicals
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_2b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BoxSumNeZeroInvariantAffineChange
import Definitions.hex_0b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VectorsLinearMapsBoundedDenominatorsAtPrime
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistPrimeDatumIntegralSupportAndInvariant
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeConditionsSelectedSet
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceUnramifiedPlace
import Definitions.hex_51.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceFlat
import Definitions.hex_fe.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceSharp
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.UnfoldLaw
open Proof.NormalFormAtPrime Proof.boxSum_ne_zero_invariant_affineChange
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {P : HeightOneSpectrum (𝓞 E)} {n' c' n c : ℕ}

theorem GlobalTheory.UnfoldLaw.unfold_law [CharZero K] (hP : IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P) (hc : 1 ≤ c) (hc' : c' = c + 1) {psi : E → K} {D : ℕ}
    (hD : 1 ≤ D) (hpsi : CharTo P D psi) (H : AddSubgroup ((Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)))
    (hq : ∀ z ∈ H, (qOf P : E) • z ∈ H) {m : ℕ} (hb : ∀ z ∈ H, IntHom P ((qOf P : E) ^ m • z))
    (hb' : ∀ z, IntHom P z → (qOf P : E) ^ m • z ∈ H) (hch : ∀ z ∈ H, IntAt P ((qOf P : E) ^ D * Loc.chArg z))
    {Psi : Loc.SF E K (n' + c') (n + c)} (hs : ∀ y, Psi y ≠ 0 → y ∈ H) (hi : ∀ y, ∀ z ∈ H, Psi (y + (qOf P : E) • z) = Psi y)
    {r : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)} {g : (Fin n → E) ≃ₗ[E] (Fin n → E)} (hr : r ∈ Loc.R1 E n c)
    (hg : ∀ x, r (Loc.inX E n c x) = Loc.inX E n c (g x)) (hH : ∀ z, r.toLinearMap ∘ₗ z ∈ H ↔ z ∈ H) {a b : K}
    (law : ∀ y, Psi (r.toLinearMap ∘ₗ y) * a = b * Psi y) {A B : ℕ} (hA : m ≤ A) (hB : m + D ≤ B) (wt : K)
    (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) :
    Loc.E1 psi (LocE.valsQ E (qOf P) A B) wt Psi (g.toLinearMap ∘ₗ xj) * a =
      (psi (Loc.n1Arg r))⁻¹ * b * Loc.E1 psi (LocE.valsQ E (qOf P) A B) wt Psi xj := by sorry
