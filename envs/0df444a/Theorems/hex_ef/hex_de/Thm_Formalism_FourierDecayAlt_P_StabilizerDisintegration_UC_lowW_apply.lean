-- Prove2me | Theorems.hex_ef.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_lowW_apply
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.lowW_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:24:19.066579+00:00
-- url     : https://prove2.me/theorems/efde931a-32df-4047-90d4-2e97a8b70ee3
-- title:
--   UC: low W apply
-- statement:
--   The UC construction uses the low W apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L309-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L309-L312

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_c9.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux2_lowW_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} (σ : Equiv.Perm (Fin m))

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.lowW_apply (v : U.LW σ → ℂ) (a b : Fin m) :
    U.lowW σ v a b = (1 : Matrix (Fin m) (Fin m) ℂ) a b +
      if h : b < a ∧ σ.symm b < σ.symm a then v ⟨(a, b), h⟩ else 0 := by sorry
