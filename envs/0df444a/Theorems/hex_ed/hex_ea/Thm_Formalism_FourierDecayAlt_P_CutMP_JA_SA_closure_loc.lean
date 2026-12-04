-- Prove2me | Theorems.hex_ed.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_closure_loc
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.closure_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:13.846822+00:00
-- url     : https://prove2.me/theorems/edeaca05-a439-582e-b8b1-920654e3f67e
-- title:
--   SA: closure loc
-- statement:
--   The SA construction uses the closure loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L219-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L219-L226

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable (P : M.Par)
variable {P}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.closure_loc {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) {a : A P (DQ P)}
    (ha : a ∈ Submonoid.closure (hatSet P L ∪ bddSet P L)) : ∀ π π', a π π' ∈ locSub P := by sorry
