-- Prove2me | Theorems.hex_e0.hex_bb.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kinv_form
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.kinv_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:54:52.490096+00:00
-- url     : https://prove2.me/theorems/e0bbd443-392c-5c92-904d-d6a1e71cc791
-- title:
--   Lowest KType Multiplicity: kinv form
-- statement:
--   The Lowest KType Multiplicity construction uses the kinv form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2118-L2230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2118-L2230

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r} {σ : Mx k r → (H →L[ℂ] H)}

theorem Formalism.MainNotions.LowestKTypeMultiplicity.kinv_form (hQ : QuotRightInv) (hLS : LALeftS) (hRK : LARightK) (hP : IsCayleyU k r ε P)
    (hσ : IsURepOn (UH (Hpk k r)) σ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) (c : ℂ)
    {π : Mx k r → (Wp →L[ℂ] Wp)} (hπ : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {B : H → Wp}
    (hB : IsBesselMapSm z (psi k r z c) σ π B) {μG μS νq : Measure (Mt k r)} (hG : IsHaarOn (UH (Hpk k r)) μG)
    (hS : IsHaarOn (Sset k r z) μS) (hq : IsQuotMeas μG μS νq) (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS0 : S ≠ ⊥)
    (hst : IsKStableOn ε (fun g => σ (P⁻¹ * g * P)) S)
    (hirr : ∀ S' : Submodule ℂ H, S' ≤ S → IsKStableOn ε (fun g => σ (P⁻¹ * g * P)) S' → S' = ⊥ ∨ S' = S)
    (hsm : ∀ u ∈ S, IsSmoothVec (k := k) (r := r) σ u) {Φ : (Fin (r + 1) → ℝ) → ENNReal} (hΦ : Measurable Φ) :
    ∃ C : ENNReal, ∀ u ∈ S,
      ∫⁻ x, Φ (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (Matrix.of x) u)‖₊ : ENNReal) ^ 2 ∂νq =
        ENNReal.ofReal (‖u‖ ^ 2) * C := by sorry
