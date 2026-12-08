-- Prove2me | Theorems.hex_fc.hex_ab.Thm_GlobalTheory_SiegelTorusInf_exists_diag_infGL
-- name    : GlobalTheory.SiegelTorusInf.exists_diag_infGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:09:04.636165+00:00
-- url     : https://prove2.me/theorems/fcab1c94-b9f0-5ec3-b1e2-da3ce1272923
-- title:
--   Siegel Torus Inf: exists diag inf GL
-- statement:
--   The Siegel Torus Inf construction uses the exists diag inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealDiagonalInfGLEqPositiveIdeleDiagonal.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealDiagonalInfGLEqPositiveIdeleDiagonal.lean#L13-L46

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_a2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealDiagonalInfGLEqPositiveIdeleDiagonal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic
  GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.SiegelTorusInf

theorem GlobalTheory.SiegelTorusInf.exists_diag_infGL (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (r : Fin a → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ d : GL (Fin a) (Cinf E), d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) ∧
      diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) = infGL E a d := by sorry
