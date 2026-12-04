-- Prove2me | Theorems.hex_e9.hex_38.Thm_GlobalTheory_DefLift_Compl_totalDegree_subst_le
-- name    : GlobalTheory.DefLift.Compl.totalDegree_subst_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:46:13.310064+00:00
-- url     : https://prove2.me/theorems/e9386518-5eff-53e2-98f7-9a0289474d6d
-- title:
--   Compl: total Degree subst le
-- statement:
--   The Compl construction uses the total Degree subst le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColStableDisjoint.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColStableDisjoint.lean#L47-L51

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_74.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AevalTotalDegreeLe
import Definitions.hex_ff.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColStableDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.MvPoly GlobalTheory.Harm Matrix
open GlobalTheory GlobalTheory.DefLift
open GlobalTheory.DefLift.Compl
variable {ι : Type} {m n : ℕ}

theorem GlobalTheory.DefLift.Compl.totalDegree_subst_le (a : ι → Matrix (Fin n) (Fin n) ℂ) (b : ι → Matrix (Fin m) (Fin m) ℂ) (P : Pol ι m n) :
    (subst a b P).totalDegree ≤ P.totalDegree := by sorry
