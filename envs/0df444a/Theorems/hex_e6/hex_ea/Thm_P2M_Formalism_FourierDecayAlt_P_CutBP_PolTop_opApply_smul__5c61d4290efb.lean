-- Prove2me | Theorems.hex_e6.hex_ea.Thm_P2M_Formalism_FourierDecayAlt_P_CutBP_PolTop_opApply_smul__5c61d4290efb
-- name    : P2M_Formalism_FourierDecayAlt_P_CutBP_PolTop_opApply_smul__5c61d4290efb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:42:16.472723+00:00
-- url     : https://prove2.me/theorems/e6ea14ba-1928-53e9-a5ba-fee5352509b0
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut BP Pol Top op Apply smul  5c61d4290efb: P2 M Formalism Fourier Decay Alt P Cut BP Pol Top op Apply smul  5c61d4290efb
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut BP Pol Top op Apply smul  5c61d4290efb construction uses the P2 M Formalism Fourier Decay Alt P Cut BP Pol Top op Apply smul  5c61d4290efb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L122-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L122-L142

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.PolTop
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_Formalism_FourierDecayAlt_P_CutBP_PolTop_opApply_smul__5c61d4290efb {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (Θ : B.DiffOp k r Wp Wq) (c : ℂ) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (g : B.Mat k r) :
    B.opApply Θ (c • F) g = c • B.opApply Θ F g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutBP».«PolTop».«opApply_smul'» := P2M_Formalism_FourierDecayAlt_P_CutBP_PolTop_opApply_smul__5c61d4290efb
