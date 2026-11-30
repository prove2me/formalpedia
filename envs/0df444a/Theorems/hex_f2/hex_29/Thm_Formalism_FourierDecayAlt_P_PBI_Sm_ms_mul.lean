-- Prove2me | Theorems.hex_f2.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_mul
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.ms_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:15.177843+00:00
-- url     : https://prove2.me/theorems/f2296bfc-1b7a-581e-b70d-898fff946b08
-- title:
--   Sm: ms mul
-- statement:
--   The Sm construction uses the ms mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L52-L55

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]

theorem Formalism.FourierDecayAlt.P.PBI.Sm.ms_mul {l : Type*} [Fintype l] {f : E → Matrix m l ℂ} {g : E → Matrix l n ℂ} (hf : MS f x)
    (hg : MS g x) : MS (fun y => f y * g y) x := by sorry
