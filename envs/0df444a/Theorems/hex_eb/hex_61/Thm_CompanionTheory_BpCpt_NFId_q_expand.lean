-- Prove2me | Theorems.hex_eb.hex_61.Thm_CompanionTheory_BpCpt_NFId_q_expand
-- name    : CompanionTheory.BpCpt.NFId.q_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:22:02.781718+00:00
-- url     : https://prove2.me/theorems/eb61f454-d4db-5854-9825-a344d333d304
-- title:
--   NFId: q expand
-- statement:
--   The NFId construction uses the q expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/JacobiFieldSquareIntegrable.lean#L150-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/JacobiFieldSquareIntegrable.lean#L150-L163

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_d9.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERAsm
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
import Definitions.hex_28.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjS
import Definitions.hex_fe.hex_d5.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_JacobiFieldSquareIntegrable
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.BpCpt CompanionTheory.BpCpt.NFId
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem CompanionTheory.BpCpt.NFId.q_expand (D : RealPlaceData k r Wp Wq) {A : ℝ} (hA : AB k r ≤ A) (s : ℂ) (w : List C.Letter)
    {X Y : Mat k r → (Wq →L[ℂ] Wp)} (hX : CkOn ⊤ (GV k r) X) (hY : CkOn ⊤ (GV k r) Y)
    (hXc : InCC A (5 + w.length * (2 * r + k + 1)) X) (hYc : InCC A (5 + w.length * (2 * r + k + 1)) Y) :
    beta D (fold s w (X + (1 : ℂ) • Y)) (X + (1 : ℂ) • Y) =
      beta D (fold s w X) X + beta D (fold s w X) Y + beta D (fold s w Y) X + beta D (fold s w Y) Y := by sorry
