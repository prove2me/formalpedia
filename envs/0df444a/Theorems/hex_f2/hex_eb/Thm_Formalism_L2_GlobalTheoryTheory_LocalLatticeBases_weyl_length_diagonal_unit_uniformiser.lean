-- Prove2me | Theorems.hex_f2.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_length_diagonal_unit_uniformiser
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_length_diagonal_unit_uniformiser
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:44:58.855042+00:00
-- url     : https://prove2.me/theorems/f2eb3f61-6aab-5419-8e68-a3d38a3d5b1c
-- title:
--   Local Lattice Bases: weyl length diagonal unit uniformiser
-- statement:
--   The Local Lattice Bases construction uses the weyl length diagonal unit uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L750-L839
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean#L750-L839

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_length_diagonal_unit_uniformiser (hν : Antitone ν) (K : Type) [Field K] [CharZero K] (O : Subring K)
    [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ) (u : Oˣ) (j : Fin r) (a : ℕ) :
    ∃ N : ℕ, Module.length O (bwA_span O hn ν ⧸ ((bwA_span O hn ν).map
        ((Formalism.GradedWeylDivisibility.rowAct K (Matrix.diagonal (Function.update 1 j (((u : O) * ϖ ^ a : O) : K)))).toLinearMap.restrictScalars O)).comap
          (bwA_span O hn ν).subtype) = N ∧
      r * N = a * Module.finrank ℤ (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) * ∑ c, Formalism.GradedWeylDivisibility.rowNu (r := r) ν c := by sorry
