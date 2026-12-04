-- Prove2me | Theorems.hex_f3.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBP_rel_mulop
-- name    : Formalism.FourierDecayAlt.P.PBP.rel_mulop
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:13:16.807458+00:00
-- url     : https://prove2.me/theorems/f3edb433-7966-5ffb-b1f1-36e9c87d04ee
-- title:
--   PBP: rel mulop
-- statement:
--   The PBP construction uses the rel mulop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasePointMemDomain.lean#L228-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasePointMemDomain.lean#L228-L240

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k n ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {π : Mx k n → (Wp →L[ℂ] Wp)} {π' : Mx k n → (Wq →L[ℂ] Wq)}
variable (hn : 1 + ρ = n) {z z' : Fin (2 * n + k + 1) → ℂ} (y : (Fin ρ → ℂ) × Mx k ρ) (hc : y.1 ∈ OmX ρ)
  (hdom : ∀ τ : ℂ, τ ≠ 0 → (pt0 hn y.1 τ, D.castM hn (ιLev k 1 ρ y.2)) ∈ DomR k n z z')
  (X : ActualOps k n z z' π π')
include hc

theorem Formalism.FourierDecayAlt.P.PBP.rel_mulop (i i' : Fin 6) (m m' : ℂ → ℂ) (hm : ContDiffOn ℝ ∞ m {τ | τ ≠ 0})
    (hm' : ContDiffOn ℝ ∞ m' {τ | τ ≠ 0})
    (h1 : ∀ (Φ : RadSp k n z z' π π') τ, τ ≠ 0 → opL (⟨0, by omega⟩ : Fin n) i
      (fun c' => (Φ : Fn k n (Wq →L[ℂ] Wp)) c' (D.castM hn (ιLev k 1 ρ y.2))) (pt0 hn y.1 τ) =
        m τ • (Φ : Fn k n (Wq →L[ℂ] Wp)) (pt0 hn y.1 τ) (D.castM hn (ιLev k 1 ρ y.2)))
    (h2 : ∀ (Φ : RadSp k n z z' π π') τ, τ ≠ 0 → opL (⟨0, by omega⟩ : Fin n) i'
      (fun c' => (Φ : Fn k n (Wq →L[ℂ] Wp)) c' (D.castM hn (ιLev k 1 ρ y.2))) (pt0 hn y.1 τ) =
        m' τ • (Φ : Fn k n (Wq →L[ℂ] Wp)) (pt0 hn y.1 τ) (D.castM hn (ιLev k 1 ρ y.2))) :
    Rel (rdL hn y hdom) (mkP (X.op ⟨0, by omega⟩ i) (X.op ⟨0, by omega⟩ i'))
      (mkP (opM (E := Wq →L[ℂ] Wp) m hm) (opM m' hm')) := by sorry
