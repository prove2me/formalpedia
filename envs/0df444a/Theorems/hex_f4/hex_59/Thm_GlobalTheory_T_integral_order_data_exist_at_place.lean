-- Prove2me | Theorems.hex_f4.hex_59.Thm_GlobalTheory_T_integral_order_data_exist_at_place
-- name    : GlobalTheory.T.integral_order_data_exist_at_place
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:06.769807+00:00
-- url     : https://prove2.me/theorems/f459e1c0-0a3b-5663-98cc-70dfb8be3527
-- title:
--   T: integral order data exist at place
-- statement:
--   The T construction uses the integral order data exist at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlaceStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOrderDataExistAtPlaceStatement.lean#L10-L11

import Mathlib
import Definitions.hex_1e.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlace
import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_1e.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlaceStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_order_data_exist_at_place : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (lv : Measure (Fv F v)), GlobalTheory.CompanionTheory.SW.IsStdV v lv → ∃ (O : Subring (Fv F v ⊗[F] E)) (S : Finset ((Fv F v ⊗[F] E)ˣ × (Fv F v ⊗[F] E))), IsOrdData (Fv F v) σ b lv O S := by sorry
