-- Prove2me | Theorems.hex_e7.hex_ae.Thm_GlobalTheory_UCls_Det_hermA_sum_idem
-- name    : GlobalTheory.UCls.Det.hermA_sum_idem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:55:14.777913+00:00
-- url     : https://prove2.me/theorems/e7aeb301-8555-5e41-bbc5-d58d9c2678e1
-- title:
--   Det: herm A sum idem
-- statement:
--   The Det construction uses the herm A sum idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L351-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L351-L367

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.UCls.Det.hermA_sum_idem (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) {T : Type} [Fintype T] [DecidableEq T]
    (ε : T → FiniteAdeleRing (𝓞 F) F) (hε : ∀ m m', ε m * ε m' = if m = m' then ε m else 0)
    (x : T → Fin n → E) (N : T → F) (hx : ∀ m, algebraMap F E (N m) = ∑ a, ∑ b, x m a * G a b * c (x m b)) :
    hermA c G (∑ m, fun j => ε m ⊗ₜ x m j) (∑ m, fun j => ε m ⊗ₜ x m j)
      = (∑ m, ε m * algebraMap F _ (N m)) ⊗ₜ 1 := by sorry
