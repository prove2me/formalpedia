-- Prove2me | Theorems.hex_df.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_cvec_sub
-- name    : Formalism.FourierDecayAlt.P.PBI.cvec_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:26:19.799969+00:00
-- url     : https://prove2.me/theorems/df29e2d0-e4d2-5275-975c-789f839c0fa6
-- title:
--   PBI: cvec sub
-- statement:
--   The PBI construction uses the cvec sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L98-L100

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
variable {k r : ℕ} {z' ν' : Fin (2 * r + k + 1) → ℂ}

theorem Formalism.FourierDecayAlt.P.PBI.cvec_sub (c d : Co r) : cvec k z' ν' (c - d) = cvec k z' ν' c - cvec k z' ν' d := by sorry
