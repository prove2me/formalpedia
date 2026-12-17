-- Prove2me | Theorems.hex_e9.hex_ed.Thm_GlobalTheory_VdmFibre_rename_lamA
-- name    : GlobalTheory.VdmFibre.rename_lamA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:48:43.473676+00:00
-- url     : https://prove2.me/theorems/e9edda7c-2c38-5c84-84a5-1ae9c9460398
-- title:
--   Vdm Fibre: rename lam A
-- statement:
--   The Vdm Fibre construction uses the rename lam A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L100-L103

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

theorem GlobalTheory.VdmFibre.rename_lamA {ι : Type} [Fintype ι] [DecidableEq ι] {N j : ℕ} (h : j ≤ N)
    (w : ι → Equiv.Perm (Fin j) × Equiv.Perm (Fin (N - j))) :
    rename (fun x : ι × Fin N => (x.1, blockPerm h (w x.1) x.2)) (lamA ι N j) = lamA ι N j := by sorry
