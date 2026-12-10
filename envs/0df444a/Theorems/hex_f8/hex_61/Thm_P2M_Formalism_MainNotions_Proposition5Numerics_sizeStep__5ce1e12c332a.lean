-- Prove2me | Theorems.hex_f8.hex_61.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_sizeStep__5ce1e12c332a
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_sizeStep__5ce1e12c332a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:54:28.541995+00:00
-- url     : https://prove2.me/theorems/f8615532-4f1c-5a7d-9188-93706e9458e9
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics size Step  5ce1e12c332a: P2 M Formalism Main Notions Proposition5 Numerics size Step  5ce1e12c332a
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics size Step  5ce1e12c332a construction uses the P2 M Formalism Main Notions Proposition5 Numerics size Step  5ce1e12c332a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SizeStepAlt.lean#L11-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SizeStepAlt.lean#L11-L144

import Definitions.hex_20.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeCubeMul
import Definitions.hex_9f.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SizeStepAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem P2M_Formalism_MainNotions_Proposition5Numerics_sizeStep__5ce1e12c332a : ∃ CDn C₁ : ℝ, 0 < CDn ∧ 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → ∀ CLa : ℝ,
  ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (n' m r : ℕ) [Fact p.Prime] [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ)
    (K : ℕ) [NeZero r] [NeZero K] (_hk : m + 1 = r + K) (F : Frames n' r) (nb : ℕ)
    (B : Fin nb → RRing O n' (r + K)),
    DataII C CLa p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K F nb B →
    ∀ [NeZero F.J],
      SizeAt (K := K) p F (fun j : ZMod F.J => (F.LLset (segZ j)).card) (dT TT lam0)
        (CDn * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a)) ∧
      (∀ (j : ZMod F.J) (u : ℕ), u < (fun j : ZMod F.J => (F.LLset (segZ j)).card) j + r →
        3 / 8 * slU F p (flatDeg lam0) Y (r + K) (fun j : ZMod F.J => (F.LLset (segZ j)).card) j u <
          Bo p F (flatDeg lam0) (segZ j) (posU F ((fun j : ZMod F.J => (F.LLset (segZ j)).card) j) (segZ j) u) / 2) ∧
      1 ≤ cPrime n' r TT.card c0 cpp cStar ∧ 1 ≤ F.J := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«sizeStep'» := P2M_Formalism_MainNotions_Proposition5Numerics_sizeStep__5ce1e12c332a
