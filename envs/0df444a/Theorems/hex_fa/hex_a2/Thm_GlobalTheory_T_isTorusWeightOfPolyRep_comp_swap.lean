-- Prove2me | Theorems.hex_fa.hex_a2.Thm_GlobalTheory_T_isTorusWeightOfPolyRep_comp_swap
-- name    : GlobalTheory.T.isTorusWeightOfPolyRep_comp_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:58:19.173687+00:00
-- url     : https://prove2.me/theorems/faa2c2f3-96a9-536f-8374-d575cf447862
-- title:
--   T: is Torus Weight Of Poly Rep comp swap
-- statement:
--   The T construction uses the is Torus Weight Of Poly Rep comp swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsTorusWeightOfPolyRepCompSwapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsTorusWeightOfPolyRepCompSwapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_73.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTorusWeightOfPolyRepCompSwap
import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTorusWeightOfPolyRepCompSwapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTorusWeightOfPolyRep_comp_swap : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ μ : Fin n → ℤ, IsWt Φ μ → ∀ i j : Fin n, IsWt Φ (μ ∘ Equiv.swap i j) := by sorry
