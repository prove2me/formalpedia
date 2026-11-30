-- Prove2me | Theorems.hex_ed.hex_31.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_rowAct
-- name    : Formalism.MainNotions.flipOneThree.Pf.qa_subY_rowAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:01:32.888902+00:00
-- url     : https://prove2.me/theorems/ed318387-749d-5794-b8f5-4ed261ddcf6d
-- title:
--   Pf: qa sub Y row Act
-- statement:
--   The Pf construction uses the qa sub Y row Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean#L122-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean#L122-L155

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.qa_subY_rowAct {A : Type} [CommRing A] {r : ℕ} (g : Matrix (Fin (r + 1 + 1)) (Fin (r + 1 + 1)) A)
    (v : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A) :
    subY A r (rowAct A g v) = rowAct (MvPolynomial (Fin r × Fin r) A) (g.map C) (subY A r v) := by sorry
