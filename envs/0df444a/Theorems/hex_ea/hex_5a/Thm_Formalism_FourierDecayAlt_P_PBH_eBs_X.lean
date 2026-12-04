-- Prove2me | Theorems.hex_ea.hex_5a.Thm_Formalism_FourierDecayAlt_P_PBH_eBs_X
-- name    : Formalism.FourierDecayAlt.P.PBH.eBs_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:13:38.116078+00:00
-- url     : https://prove2.me/theorems/ea5af4f5-a5dd-5c10-ad02-7c5afef91fd5
-- title:
--   PBH: e Bs X
-- statement:
--   The PBH construction uses the e Bs X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L18-L22

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.eBs_X {n ρ' : ℕ} (p : Fin (2 * (n + ρ') + k + 1)) (hp : p.val < n) :
    (U.eB k n ρ').symm p = Sum.inl (Sum.inl ⟨p.val, hp⟩) := by sorry
