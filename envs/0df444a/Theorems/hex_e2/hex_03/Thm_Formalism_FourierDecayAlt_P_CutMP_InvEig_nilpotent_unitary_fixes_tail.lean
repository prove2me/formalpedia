-- Prove2me | Theorems.hex_e2.hex_03.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_nilpotent_unitary_fixes_tail
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.nilpotent_unitary_fixes_tail
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:02:07.615627+00:00
-- url     : https://prove2.me/theorems/e2039003-e7e2-5668-9281-689a3c81d511
-- title:
--   Inv Eig: nilpotent unitary fixes tail
-- statement:
--   The Inv Eig construction uses the nilpotent unitary fixes tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L131-L139

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.nilpotent_unitary_fixes_tail {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r} (hz' : inWb k r z') (hw : w ∈ UWset k r z')
    (hm : m ∈ Nset k r) (i : Fin (2 * r + k + 1)) (hi : r ≤ i.val) : ((m * w) *ᵥ z') i = z' i := by sorry
