-- Prove2me | Theorems.hex_f5.hex_4c.Thm_GlobalTheory_CompanionTheory_TyFinRow_wh_eq_col
-- name    : GlobalTheory.CompanionTheory.TyFinRow.wh_eq_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:16.688153+00:00
-- url     : https://prove2.me/theorems/f54ce54b-8d5b-5965-a4d4-c0e99691b560
-- title:
--   Ty Fin Row: wh eq col
-- statement:
--   The Ty Fin Row construction uses the wh eq col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowToColumnReduction.lean#L109-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowToColumnReduction.lean#L109-L125

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_a5.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainIndependenceStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinRow
variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFinRow.wh_eq_col (hS : St.WhSym) (hC : St.ChainIndep) {m j N o t : ℕ} (h : m + j = N) (ho : o ≤ m)
    (ht : t < m) (ψ₀ : AddChar K ℂ) (hψ : ψ₀ ≠ 1) (χ : GL (Fin N) K → ℂ)
    (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) {Φ : Fin N → Fin N → Prop} {E : Fin N → Fin N → K}
    (hΦ : (fun x y => Φ (eo h ho x) (eo h ho y)) = chainPat m j t)
    (hE : (fun x y => E (eo h ho x) (eo h ho y)) = chainE K m j) :
    wh Φ E ψ₀ χ = wh (colPat N j) (cutE K N j) ψ₀ χ := by sorry
