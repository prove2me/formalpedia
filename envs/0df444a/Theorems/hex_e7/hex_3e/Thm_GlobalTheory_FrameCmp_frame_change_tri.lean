-- Prove2me | Theorems.hex_e7.hex_3e.Thm_GlobalTheory_FrameCmp_frame_change_tri
-- name    : GlobalTheory.FrameCmp.frame_change_tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:09:44.133114+00:00
-- url     : https://prove2.me/theorems/e73e0c44-8fc5-5e5b-98d6-78856918e76b
-- title:
--   Frame Cmp: frame change tri
-- statement:
--   The Frame Cmp construction uses the frame change tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameChangeTri.lean#L120-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameChangeTri.lean#L120-L376

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameChangeTri
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)

theorem GlobalTheory.FrameCmp.frame_change_tri : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean w → ∀ {g : ℕ}
    (Ub U' Ha Hb : Matrix (Fin (g + g)) (Fin g) K) (Lb L' : Matrix (Fin g) (Fin (g + g)) K)
    (J Ji Ji' P Q : Matrix (Fin (g + g)) (Fin (g + g)) K) (Bb B' : Matrix (Fin g) (Fin g) K) (η ε : ℝ),
    0 < η → η ≤ 1 → 0 ≤ ε → P * Q = 1 → J * Ji = 1 → Q.transpose * J * Q * Ji' = 1 → Lb * Ub = 1 → L' * U' = 1 →
    Bb.BlockTriangular id → B'.BlockTriangular id → (∀ i, Bb i i ≠ 0) → (∀ i, B' i i ≠ 0) →
    Ub = Hb * Bb → U' = P * Ha * B' → (∀ i j, w (J i j) ≤ 1) → (∀ i j, w (P i j) ≤ η⁻¹ ∧ w (Q i j) ≤ η⁻¹) →
    (∀ i j, w (compl Ub Lb Ji i j) ≤ 1) → (∀ i j, w (compl U' L' Ji' i j) ≤ 1) → w (compl U' L' Ji').det = 1 →
    (∀ u u' : Fin g → K, supN w (Ha.mulVec u) ≤ 1 → supN w (Ha.mulVec u') ≤ 1 →
      w (dotProduct (Ha.mulVec u) (J.mulVec (Ha.mulVec u'))) ≤ ε) →
    (∀ u : Fin g → K, supN w (Ha.mulVec u) ≤ 1 → supN w (Hb.mulVec u - Ha.mulVec u) ≤ ε) →
    (∀ u : Fin g → K, supN w (Hb.mulVec u) ≤ 1 → supN w (Ha.mulVec u - Hb.mulVec u) ≤ ε) →
    ∀ i : Fin (g + g), (∀ j, j < i → w (((compl U' L' Ji')⁻¹ * P * compl Ub Lb Ji) i j) ≤ ε / η ^ 3) ∧
      w (((compl U' L' Ji')⁻¹ * P * compl Ub Lb Ji) i i -
        Fin.addCases (motive := fun _ => K) (fun l => Bb l l / B' l l) (fun l => B' l.rev l.rev / Bb l.rev l.rev) i) ≤
        ε / η ^ 3 := by sorry
