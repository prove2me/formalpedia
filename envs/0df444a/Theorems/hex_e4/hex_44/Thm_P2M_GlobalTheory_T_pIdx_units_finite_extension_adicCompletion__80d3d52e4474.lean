-- Prove2me | Theorems.hex_e4.hex_44.Thm_P2M_GlobalTheory_T_pIdx_units_finite_extension_adicCompletion__80d3d52e4474
-- name    : P2M_GlobalTheory_T_pIdx_units_finite_extension_adicCompletion__80d3d52e4474
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:34:47.819524+00:00
-- url     : https://prove2.me/theorems/e4446345-611d-4bf7-870f-c8a1d079a9f3
-- title:
--   P2 M Global Theory T p Idx units finite extension adic Completion  80d3d52e4474: P2 M Global Theory T p Idx units finite extension adic Completion  80d3d52e4474
-- statement:
--   The P2 M Global Theory T p Idx units finite extension adic Completion  80d3d52e4474 construction uses the P2 M Global Theory T p Idx units finite extension adic Completion  80d3d52e4474 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PIdxUnitsFiniteExtensionAdicCompletionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PIdxUnitsFiniteExtensionAdicCompletionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_de.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PIdxUnitsFiniteExtensionAdicCompletion
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PIdxUnitsFiniteExtensionAdicCompletionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_pIdx_units_finite_extension_adicCompletion__80d3d52e4474 : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) (L : Type) [Field L] [Algebra (v.adicCompletion F) L] [FiniteDimensional (v.adicCompletion F) L], 0 < p → v.valuation F (p : F) = WithZero.exp (-(e : ℤ)) → pTor p (⊤ : Subgroup Lˣ) ≠ 0 ∧ pIdx p (⊤ : Subgroup Lˣ) = p * (Ideal.absNorm v.asIdeal ^ e) ^ Module.finrank (v.adicCompletion F) L * pTor p (⊤ : Subgroup Lˣ) := by sorry

alias «GlobalTheory».«T».«pIdx_units_finite_extension_adicCompletion'» := P2M_GlobalTheory_T_pIdx_units_finite_extension_adicCompletion__80d3d52e4474
