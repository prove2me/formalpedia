-- Prove2me | Theorems.hex_f8.hex_03.Thm_Formalism_FourierDecayAlt_P_PBI_hco_symm
-- name    : Formalism.FourierDecayAlt.P.PBI.hco_symm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:02:12.26372+00:00
-- url     : https://prove2.me/theorems/f8038720-8a59-5a9f-91ea-130d49d678c5
-- title:
--   PBI: hco symm
-- statement:
--   The PBI construction uses the hco symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L75-L82

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T' : ℝ)

theorem Formalism.FourierDecayAlt.P.PBI.hco_symm (c d : Co r) : hco T' d c = conj (hco T' c d) := by sorry
