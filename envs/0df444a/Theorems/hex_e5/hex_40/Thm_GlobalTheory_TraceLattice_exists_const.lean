-- Prove2me | Theorems.hex_e5.hex_40.Thm_GlobalTheory_TraceLattice_exists_const
-- name    : GlobalTheory.TraceLattice.exists_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:41:33.906515+00:00
-- url     : https://prove2.me/theorems/e5404a97-70e1-5c6c-b0c7-baf23685a8be
-- title:
--   Trace Lattice: exists const
-- statement:
--   The Trace Lattice construction uses the exists const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistTrivialOnRational.lean#L185-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistTrivialOnRational.lean#L185-L252

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelCoverDatumSimilitudeAdjointTransport
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetCharacterReductionInvariant
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const
import Theorems.hex_56.hex_68.Thm_GlobalTheory_CMSpreadCompare_exists_const
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_f5.hex_43.Thm_GlobalTheory_FrameLift_exists_const
import Theorems.hex_24.hex_05.Thm_GlobalTheory_RigidLinearisation_exists_const
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.ShortMove
open scoped TensorProduct
variable {D : D7}
variable {j : ℕ} {w : WeightFamilies.Wt D j}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.TraceLattice.exists_const (T : Full D) (hT : LawsFull T) (hj : InR D j) (hxi : TwistTrivialOnRational T j) (hw : D.R.r ≤ w.n)
    (γ : LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l) :
    ∃ u : T.Q.c.F, u ≠ 0 ∧ ∀ Λ N P x x' f f', GoodDatum T.toTop j w Λ N P → IsRightMul γ x' x →
      IsSeries T.toTop j w Λ N P x f → IsSeries T.toTop j w Λ N P x' f' → mv T.toTop j γ f = u • f' := by sorry
