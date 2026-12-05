-- Prove2me | Theorems.hex_dd.hex_47.Thm_GlobalTheory_T_latticeKernel_le_of_matrixLatticeIndex_eq
-- name    : GlobalTheory.T.latticeKernel_le_of_matrixLatticeIndex_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:37:35.291574+00:00
-- url     : https://prove2.me/theorems/dd478792-0222-5b98-95a0-a50f477884a6
-- title:
--   T: lattice Kernel le of matrix Lattice Index eq
-- statement:
--   The T construction uses the lattice Kernel le of matrix Lattice Index eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeKernelLeOfMatrixLatticeIndexEqStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeKernelLeOfMatrixLatticeIndexEqStatement.lean#L8-L13

import Mathlib
import Definitions.hex_48.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeKernelLeOfMatrixLatticeIndexEq
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_81.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeKernelLeOfMatrixLatticeIndexEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeKernel_le_of_matrixLatticeIndex_eq : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q : ℕ),
    Formalism.UG.IsUnramInv ϖ σ q → ∀ (n n' : ℕ) (x y : Matrix (Fin n') (Fin n) L),
    (∀ u : Fin n → L, (∀ i, u i ∈ Formalism.UG.intL L) → (∀ i, (x *ᵥ u) i ∈ Formalism.UG.intL L) → ∀ i, (y *ᵥ u) i ∈ Formalism.UG.intL L) →
    GlobalTheory.Hk3.HoweDuality.latIdx y = GlobalTheory.Hk3.HoweDuality.latIdx x →
    ∀ u : Fin n → L, (∀ i, u i ∈ Formalism.UG.intL L) → (∀ i, (y *ᵥ u) i ∈ Formalism.UG.intL L) → ∀ i, (x *ᵥ u) i ∈ Formalism.UG.intL L := by sorry
