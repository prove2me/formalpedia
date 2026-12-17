-- Prove2me | Theorems.hex_e4.hex_b9.Thm_GlobalTheory_VdmFibre_rename_pLow
-- name    : GlobalTheory.VdmFibre.rename_pLow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:15:20.15104+00:00
-- url     : https://prove2.me/theorems/e4b91086-675b-5017-9b3f-bb2cabad9781
-- title:
--   Vdm Fibre: rename p Low
-- statement:
--   The Vdm Fibre construction uses the rename p Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L81-L88

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.CovTestDR
noncomputable section
open GlobalTheory GlobalTheory.VdmFibre

theorem GlobalTheory.VdmFibre.rename_pLow {ι : Type} [Fintype ι] [DecidableEq ι] {N j : ℕ} (h : j ≤ N)
    (w : ι → Equiv.Perm (Fin j) × Equiv.Perm (Fin (N - j))) (τ : ι) :
    rename (fun x : ι × Fin N => (x.1, blockPerm h (w x.1) x.2)) (pLow j τ 1 : Pol ι N) = pLow j τ 1 := by sorry
