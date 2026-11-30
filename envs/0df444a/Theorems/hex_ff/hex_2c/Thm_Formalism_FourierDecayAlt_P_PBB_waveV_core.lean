-- Prove2me | Theorems.hex_ff.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBB_waveV_core
-- name    : Formalism.FourierDecayAlt.P.PBB.waveV_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:03.969152+00:00
-- url     : https://prove2.me/theorems/ff2c7441-51f2-50ba-a22f-26765847697f
-- title:
--   PBB: wave V core
-- statement:
--   The PBB construction uses the wave V core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleWordMemBoundedLetterLists.lean#L226-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleWordMemBoundedLetterLists.lean#L226-L322

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.PBB.waveV_core (S : C.HidaSetting E Wp Wq) (X : ℕ → Fin S.f → ℝ) (hW : ∀ v, KB.WaveLoc S v fun i => X i v)
    (ε : ℝ) (hε : 0 < ε) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ S.G.r + 1) (w : S.W)
    (hcnt : S.base.cnt w + C.Kst ≤ S.Ntop) :
    ∃ θ : Finset (Fin S.f) → S.W → ℝ, (∀ A, TB.IsProb (S.base.Wb (S.base.cnt w + C.Kst)) (θ A)) ∧
      ∀ Y : Finset (TB.Pt E), (∀ h ∈ Y, TB.level h = i - 1) → ∀ κ, TB.PSDOn Y κ →
        ∀ (L : Fin S.f → ℂ) (A : Finset (Fin S.f)),
          (∏ v ∈ A, ‖L v‖ ^ C.Kst) * ‖KB.NhatV S ε i w Y κ L‖ ≤
            (∏ v ∈ A, X i v ^ C.Kst) *
              ∑ w' ∈ S.base.Wb (S.base.cnt w + C.Kst), θ A w' * S.base.N0 ε (i - 1) w' Y κ := by sorry
