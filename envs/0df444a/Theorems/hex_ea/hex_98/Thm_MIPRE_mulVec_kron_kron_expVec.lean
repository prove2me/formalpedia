-- Prove2me | Theorems.hex_ea.hex_98.Thm_MIPRE_mulVec_kron_kron_expVec
-- name    : MIPRE.mulVec_kron_kron_expVec
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:53:34.918197+00:00
-- url     : https://prove2.me/theorems/ea98f697-c6fa-494b-b1fb-0f954b958b50
-- title:
--   An operator of product form on each party acts factor by factor
-- statement:
--   A statement of the module `MIPRE.Foundations.Expanded` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The expanded state, and an inert ancilla. The expansion stage of the Pauli appendix (`sec:expanding`) adjoins a maximally entangled pair of ancilla registers to each player and then **re-bipartitions**: Alice's party becomes her own register together with her half of the ancilla, and Bob's becomes his register together with the *other* half. This file is that construction, for an arbitrary ancilla state.
--
--   **An operator of product form on each party acts factor by factor.**
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open Finset Matrix
--   open scoped Kronecker ComplexOrder MatrixOrder
--   variable {dA dB anc anc' : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
--
--   theorem MIPRE.mulVec_kron_kron_expVec (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) (X : Matrix dA dA ℂ)
--       (Y : Matrix anc anc ℂ) (X' : Matrix dB dB ℂ) (Y' : Matrix anc' anc' ℂ) :
--       (((X ⊗ₖ Y) ⊗ₖ (X' ⊗ₖ Y')) *ᵥ expVec ψ e)
--         = expVec ((X ⊗ₖ X') *ᵥ ψ) ((Y ⊗ₖ Y') *ᵥ e)
--   ```
--
--   **Formalization Note** `MIPRE.mulVec_kron_kron_expVec` is declared in `MIPRE/Foundations/Expanded.lean`, lines 164–182. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Expanded.lean#L164-L182; blueprint def:expanded-state

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.IntervalCases
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded

open MIPRE
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {dA dB anc anc' : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype anc] [DecidableEq anc] [Fintype anc'] [DecidableEq anc']

theorem MIPRE.mulVec_kron_kron_expVec (ψ : dA × dB → ℂ) (e : anc × anc' → ℂ) (X : Matrix dA dA ℂ)
    (Y : Matrix anc anc ℂ) (X' : Matrix dB dB ℂ) (Y' : Matrix anc' anc' ℂ) :
    (((X ⊗ₖ Y) ⊗ₖ (X' ⊗ₖ Y')) *ᵥ expVec ψ e)
      = expVec ((X ⊗ₖ X') *ᵥ ψ) ((Y ⊗ₖ Y') *ᵥ e) := by sorry
