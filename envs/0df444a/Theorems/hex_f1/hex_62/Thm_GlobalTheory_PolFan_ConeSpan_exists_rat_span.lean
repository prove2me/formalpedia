-- Prove2me | Theorems.hex_f1.hex_62.Thm_GlobalTheory_PolFan_ConeSpan_exists_rat_span
-- name    : GlobalTheory.PolFan.ConeSpan.exists_rat_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T15:38:43.200461+00:00
-- url     : https://prove2.me/theorems/f1627050-daef-51ed-9ac0-c947f63d9f12
-- title:
--   Cone Span: exists rat span
-- statement:
--   The Cone Span construction uses the exists rat span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNonnegCombOfMemPsdCone.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNonnegCombOfMemPsdCone.lean#L17-L19

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefQuadMarginStatement
import Definitions.hex_fb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealBilinFormEqSumAdditiveImageIntFormsStatement
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegCombOfMemPsdCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.ConeSpan

theorem GlobalTheory.PolFan.ConeSpan.exists_rat_span {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (B : L →ₗ[ℤ] L →ₗ[ℤ] ℝ) : ∃ (n : ℕ) (w : Fin n → ℝ) (Q : Fin n → LinearMap.BilinForm ℤ L),
      B = ∑ j, w j • toReal (Q j) ∧ ∀ j, ∃ g : ℝ →+ ℝ, ∀ y z, (Q j y z : ℝ) = g (B y z) := by sorry
