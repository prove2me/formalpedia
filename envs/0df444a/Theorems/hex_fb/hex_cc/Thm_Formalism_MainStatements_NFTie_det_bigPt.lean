-- Prove2me | Theorems.hex_fb.hex_cc.Thm_Formalism_MainStatements_NFTie_det_bigPt
-- name    : Formalism.MainStatements.NFTie.det_bigPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:49:33.989497+00:00
-- url     : https://prove2.me/theorems/fbcc6dca-f1f0-5605-8f18-dfeecdf07a66
-- title:
--   NFTie: det big Pt
-- statement:
--   The NFTie construction uses the det big Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/NumberFieldModels/StepCpt.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/NumberFieldModels/StepCpt.lean#L34-L37

import Definitions.hex_c7.hex_94.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_HsVecProjLe
import Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
import Definitions.hex_42.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP.Gauge
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.MainStatements.NFTie.det_bigPt (r : ℕ) (c : Fin (r + 1) → ℂ) :
    (D.ptMatN (TBB.bigPt r c) (r + 1)).det = (∏ l : Fin r, c l.castSucc) * c (Fin.last r) := by sorry
