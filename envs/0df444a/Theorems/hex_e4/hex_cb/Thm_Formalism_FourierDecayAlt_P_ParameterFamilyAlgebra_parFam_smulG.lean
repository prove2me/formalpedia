-- Prove2me | Theorems.hex_e4.hex_cb.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parFam_smulG
-- name    : Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parFam_smulG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:33:53.745367+00:00
-- url     : https://prove2.me/theorems/e4cb6dc9-dc87-5d19-ae9b-819bf03b80ea
-- title:
--   Parameter Family Algebra: par Fam smul G
-- statement:
--   The Parameter Family Algebra construction uses the par Fam smul G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothGConst.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothGConst.lean#L67-L77

import Definitions.hex_70.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParFamIntegrable
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_ff.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
variable {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parFam_smulG {Par : Type} [NormedAddCommGroup Par] [NormedSpace ℝ Par] {U₀ : Set (Par × Mt k ρ)}
    {a : Q.Mx k ρ → ℂ} (ha : SmoothG k ρ a) {f : Par × Mt k ρ → E} (hf : PBI.ParFam k ρ U₀ f) :
    PBI.ParFam k ρ U₀ (fun q => a (Matrix.of q.2) • f q) := by sorry
