-- Prove2me | Theorems.hex_f3.hex_bf.Thm_MIPRE_QLD_MS_close_of_fail
-- name    : MIPRE.QLD.MS.close_of_fail
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:03:03.87401+00:00
-- url     : https://prove2.me/theorems/f3bfbf04-93d6-4542-9441-7467519bbfa2
-- title:
--   The closeness hypothesis, with γ = 12 √ε
-- statement:
--   A statement of the module `MIPRE.Background.QLD.Anticomm` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Direct Magic Square anticommutation. Blueprint `lem:ms-direct-anticomm`: a strategy failing the Magic Square game with probability `ε` has `‖{B₁, B₅}|ψ⟩‖² ≤ 186624 ε` for the *original* `±1`-observables of the two players --- no isometry, no projectivity, no extracted EPR pairs. This is the only thing the Pauli basis test consumes from the Magic Square, and it is much weaker than the full rigidity theorem `thm:ms-rigidity`, which this repository does not prove.
--
--   **The closeness hypothesis, with `γ = 12 √ε`.**
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.QLD
--   open MIPRE.QLD.MS
--   open Finset Matrix Kronecker MIPRE MIPRE.LCS MIPRE.LCS.MagicSquare
--   open scoped ComplexOrder MatrixOrder
--   variable {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
--   variable {MA : layout.Question → POVM layout.Answer dA}
--   variable {MB : layout.Question → POVM layout.Answer dB}
--   variable {MA : layout.Question → POVM layout.Answer dA}
--   variable {ψ : dA × dB → ℂ} {MA : layout.Question → POVM layout.Answer dA}
--
--   theorem MIPRE.QLD.MS.close_of_fail (hψ : star ψ ⬝ᵥ ψ = 1) (D : Dilated MA) {ε : ℝ} (hε : 0 ≤ ε)
--       (hfail : 1 - povmValue nonlocalGame ψ MA MB ≤ ε) :
--       ∀ c j, snorm (dst ψ) (aOp (refl D c j) - bOp (bobs MB (cell c j)))
--         ≤ 12 * Real.sqrt ε
--   ```
--
--   **Formalization Note** `MIPRE.QLD.MS.close_of_fail` is declared in `MIPRE/Background/QLD/Anticomm.lean`, lines 970–993. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/QLD/Anticomm.lean#L970-L993

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_eb.hex_bf.Def_MIPRE_Foundations_RegisterReindex_B
import Definitions.hex_31.hex_23.Def_MIPRE_LCS_Basic
import Definitions.hex_3c.hex_05.Def_MIPRE_LCS_Common
import Definitions.hex_bb.hex_08.Def_MIPRE_LCS_Measurement
import Definitions.hex_72.hex_95.Def_MIPRE_LCS_Observable
import Definitions.hex_79.hex_ba.Def_MIPRE_LCS_Strategy_ObservableToProjector
import Definitions.hex_0a.hex_36.Def_MIPRE_LCS_NonlocalGame
import Definitions.hex_f4.hex_df.Def_MIPRE_LCS_Pauli
import Definitions.hex_63.hex_d1.Def_MIPRE_LCS_MagicSquare_Strategy
import Definitions.hex_07.hex_e6.Def_MIPRE_LCS_MagicSquare_Game
import Definitions.hex_01.hex_d9.Def_MIPRE_Foundations_Swap
import Definitions.hex_21.hex_65.Def_MIPRE_Background_QLD_Anticomm

open MIPRE
open MIPRE.QLD
open MIPRE.QLD.MS
open Finset Matrix Kronecker MIPRE MIPRE.LCS MIPRE.LCS.MagicSquare
open scoped ComplexOrder MatrixOrder
variable {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
variable {MA : layout.Question → POVM layout.Answer dA}
variable {MB : layout.Question → POVM layout.Answer dB}
variable {MA : layout.Question → POVM layout.Answer dA}
variable {ψ : dA × dB → ℂ} {MA : layout.Question → POVM layout.Answer dA}
  {MB : layout.Question → POVM layout.Answer dB}

theorem MIPRE.QLD.MS.close_of_fail (hψ : star ψ ⬝ᵥ ψ = 1) (D : Dilated MA) {ε : ℝ} (hε : 0 ≤ ε)
    (hfail : 1 - povmValue nonlocalGame ψ MA MB ≤ ε) :
    ∀ c j, snorm (dst ψ) (aOp (refl D c j) - bOp (bobs MB (cell c j)))
      ≤ 12 * Real.sqrt ε := by sorry
