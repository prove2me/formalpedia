-- Prove2me | Theorems.hex_e0.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBI_cvec_sum
-- name    : Formalism.FourierDecayAlt.P.PBI.cvec_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:13:47.469764+00:00
-- url     : https://prove2.me/theorems/e0eddaf2-a56b-528a-af93-9c05835e0e66
-- title:
--   PBI: cvec sum
-- statement:
--   The PBI construction uses the cvec sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L102-L107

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

theorem Formalism.FourierDecayAlt.P.PBI.cvec_sum {ι : Type*} (s : Finset ι) (f : ι → Co r) :
    cvec k z' ν' (∑ i ∈ s, f i) = ∑ i ∈ s, cvec k z' ν' (f i) := by sorry
