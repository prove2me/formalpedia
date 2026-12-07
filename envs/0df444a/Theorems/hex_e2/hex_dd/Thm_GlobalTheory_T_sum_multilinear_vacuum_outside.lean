-- Prove2me | Theorems.hex_e2.hex_dd.Thm_GlobalTheory_T_sum_multilinear_vacuum_outside
-- name    : GlobalTheory.T.sum_multilinear_vacuum_outside
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:35.213672+00:00
-- url     : https://prove2.me/theorems/e2dd9d33-656a-5ce8-ba59-248e7599cb70
-- title:
--   T: sum multilinear vacuum outside
-- statement:
--   The T construction uses the sum multilinear vacuum outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMultilinearVacuumOutsideStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMultilinearVacuumOutsideStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMultilinearVacuumOutside
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_78.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMultilinearVacuumOutsideStatement
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_multilinear_vacuum_outside : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n d : ℕ) (Y : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n) (W : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E d) (M : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Model σ Y W) (ψ : AddChar (AF F) ℂ), M.IsGood ψ → ∀ (T : Finset (Pl F)) (m : ℕ) (f : Fin m → SInf F (Fin n × Fin d)) (φ : Fin m → ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ), (∀ j, ∀ v ∉ T, φ j v = M.vac v) → ∑ j, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (f j) (φ j) = 0 → ∀ (P₀ : Type) [AddCommGroup P₀] [Module ℂ P₀] (P : Pl F → Type) [∀ v, AddCommGroup (P v)] [∀ v, Module ℂ (P v)] (q₀ : SInf F (Fin n × Fin d) →ₗ[ℂ] P₀) (q : ∀ v, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] P v), ∑ j, q₀ (f j) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (fun v : T => q v (φ j v)) = 0 := by sorry
