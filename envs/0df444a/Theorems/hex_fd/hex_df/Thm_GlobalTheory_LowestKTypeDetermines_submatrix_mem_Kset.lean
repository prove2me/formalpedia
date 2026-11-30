-- Prove2me | Theorems.hex_fd.hex_df.Thm_GlobalTheory_LowestKTypeDetermines_submatrix_mem_Kset
-- name    : GlobalTheory.LowestKTypeDetermines.submatrix_mem_Kset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:38.838085+00:00
-- url     : https://prove2.me/theorems/fddf54f0-72ad-51ee-a9bb-716ae582404a
-- title:
--   Lowest KType Determines: submatrix mem Kset
-- statement:
--   The Lowest KType Determines construction uses the submatrix mem Kset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L82-L91

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}

theorem GlobalTheory.LowestKTypeDetermines.submatrix_mem_Kset (s : Equiv.Perm (Fin n)) (hε : ∀ a, ε' a = ε (s a)) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ Kset ε') : g.submatrix s.symm s.symm ∈ Kset ε := by sorry
