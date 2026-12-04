-- Prove2me | Theorems.hex_f5.hex_af.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_dmin_eq
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.dmin_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:39:01.625302+00:00
-- url     : https://prove2.me/theorems/f5af5811-d1b3-54a5-8297-c7d013c60512
-- title:
--   Sym: dmin eq
-- statement:
--   The Sym construction uses the dmin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermSumRight.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermSumRight.lean#L54-L62

import Definitions.hex_57.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolW
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.dmin_eq (z z' : Fin (2 * r + k + 1) → ℂ) (g : B.Mat k r) (a : ℕ) (ha : a ≤ r) :
    Dmin k r z z' g ⟨a, by omega⟩ = (Mblk g a ha).det := by sorry
