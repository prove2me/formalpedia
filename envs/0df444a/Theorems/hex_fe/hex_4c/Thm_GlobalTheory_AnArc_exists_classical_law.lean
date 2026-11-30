-- Prove2me | Theorems.hex_fe.hex_4c.Thm_GlobalTheory_AnArc_exists_classical_law
-- name    : GlobalTheory.AnArc.exists_classical_law
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:31:01.935919+00:00
-- url     : https://prove2.me/theorems/fe4c7a9c-1e7c-4a57-a5a2-a06c0bd9d0e2
-- title:
--   An Arc: exists classical law
-- statement:
--   The An Arc construction uses the exists classical law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean#L305-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean#L305-L357

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.AnArc
open ThetaCompare
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O}
variable {g : ℕ} {Φ : A.V ≃ₗ[ℂ] (Fin g → ℂ)} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] A.La} {S : Finset (Fin g)}
  {τ : ℂ → Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.AnArc.exists_classical_law (hEF : ∀ u v, A.EF (bas u) (bas v) = -omegaStd u v)
    (hS : ∀ u, (bas u).y = 0 ↔ ∀ k ∈ S, u (.inr k) = 0)
    (hΦ : ∀ w u, Φ (A.Pw w (bas u)) = τ w *ᵥ ofIntVec (fun k => u (.inr k)) + ofIntVec (fun k => u (.inl k))) :
    ∃ (B : A.V →ₗ[ℂ] A.V →ₗ[ℂ] ℂ) (χ : (Fin g → ℤ) → (Fin g → ℤ) → ℂ), (∀ v v', B v v' = B v' v) ∧
      (∀ v l, B v (l, 0) = 0) ∧ χ 0 0 = 1 ∧ (∀ n m, χ (-n) (-m) = χ n m) ∧ (∀ k ∈ S, χ 0 (Pi.single k 1) = 1) ∧
      ∀ w n m v, Complex.exp (-B (v + A.Pw w (bas (Sum.elim m n))) (v + A.Pw w (bas (Sum.elim m n)))) *
          A.perFactor w (bas (Sum.elim m n)) v =
        χ n m * eC (-((1 : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ w *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ Φ v)) *
          Complex.exp (-B v v) := by sorry
