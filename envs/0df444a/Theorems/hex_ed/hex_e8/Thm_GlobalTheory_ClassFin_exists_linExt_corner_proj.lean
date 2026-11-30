-- Prove2me | Theorems.hex_ed.hex_e8.Thm_GlobalTheory_ClassFin_exists_linExt_corner_proj
-- name    : GlobalTheory.ClassFin.exists_linExt_corner_proj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:30:20.962817+00:00
-- url     : https://prove2.me/theorems/ede8912a-a95b-4ce4-9339-6f9fa908f7a9
-- title:
--   Class Fin: exists lin Ext corner proj
-- statement:
--   The Class Fin construction uses the exists lin Ext corner proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatLinearParamBlockDiagKernel.lean#L17-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatLinearParamBlockDiagKernel.lean#L17-L52

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneAddSmulMemOfSqZeroStatement
import Definitions.hex_76.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatProjectorOfAutStableMatricesStatement
import Definitions.hex_5e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatLinearParamBlockDiagKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.exists_linExt_corner_proj : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ), IsQGroup Γ → e * e = e → ∃ c : ι × ι → ι × ι → ℚ, (∀ X : Matrix ι ι ℂ, 1 + linExt c X ∈ Γ ∧ e.map (algebraMap ℚ ℂ) * linExt c X * (1 - e.map (algebraMap ℚ ℂ)) = linExt c X) ∧ ∀ ε : Matrix ι ι ℂ, 1 + ε ∈ Γ → e.map (algebraMap ℚ ℂ) * ε * (1 - e.map (algebraMap ℚ ℂ)) = ε → linExt c ε = ε := by sorry
