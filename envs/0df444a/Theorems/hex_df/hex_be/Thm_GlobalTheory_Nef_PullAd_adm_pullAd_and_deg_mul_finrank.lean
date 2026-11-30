-- Prove2me | Theorems.hex_df.hex_be.Thm_GlobalTheory_Nef_PullAd_adm_pullAd_and_deg_mul_finrank
-- name    : GlobalTheory.Nef.PullAd.adm_pullAd_and_deg_mul_finrank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:51.95455+00:00
-- url     : https://prove2.me/theorems/dfbe6f6b-ab72-5ccb-9dcb-97825e95c980
-- title:
--   Pull Ad: adm pull Ad and deg mul finrank
-- statement:
--   The Pull Ad construction uses the adm pull Ad and deg mul finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdmissibleAdelicMatrixFamilyPullbackExtension.lean#L69-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdmissibleAdelicMatrixFamilyPullbackExtension.lean#L69-L146

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrderPlacesAboveEqFinrankMulStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_4e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option autoImplicit false
open GlobalTheory GlobalTheory.Nef GlobalTheory.Nef.PullAd

theorem GlobalTheory.Nef.PullAd.adm_pullAd_and_deg_mul_finrank : ∀ (k F E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E], IsFF k F →
  ∀ ρ : Place k E → Place k F, IsRes ρ → ∀ (n : ℕ) (g : Place k F → Matrix (Fin n) (Fin n) F), admitted g → admitted (pullAd ρ g) ∧ deg (pullAd ρ g) = Module.finrank F E * deg g ∧ (∀ w : Fin n → F, w ≠ 0 → degLine (pullAd ρ g) (fun i => algebraMap F E (w i)) = Module.finrank F E * degLine g w) ∧ ∀ b : ℝ, LinesLE g b → LinesLE (pullAd ρ g) (b * Module.finrank F E) := by sorry
