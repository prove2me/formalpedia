-- Prove2me | Theorems.hex_f7.hex_ec.Thm_MIPRE_CL_Detyping_numbered_linear_content
-- name    : MIPRE.CL.Detyping.numbered_linear_content
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:13:36.38316+00:00
-- url     : https://prove2.me/theorems/f7eccb3a-ac72-4208-8ebe-6af97f8a8838
-- title:
--   Content-level linear queries prepend a zero graph block
-- statement:
--   A statement of the module `MIPRE.Foundations.CL.DetypingProgQueries` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Bit-list query formulas for the numbered detyping sampler. These identities connect the semantic CL construction to the executable router's graph-prefix and content-suffix operations. Prefix validity for forwarded content queries is derived from the original numbered prefix.
--
--   Content-level linear queries prepend a zero graph block.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.CL
--   open MIPRE.CL.Detyping
--   open Finset Classical
--   variable {T : Type*} [Fintype T] [DecidableEq T]
--
--   theorem MIPRE.CL.Detyping.numbered_linear_content {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
--       (P : T → CLFun 𝔽₂ (Fin s) ℓ) (r : ℕ)
--       (u y : Cost.BitStr) (hu : u.length = graphDim T + s) (hy : y.length = graphDim T + s) :
--       toBits ((numbered E w P).mapOfPrefix (r + 2)
--         (ofBits (graphDim T + s) u) (ofBits (graphDim T + s) y)) =
--         List.replicate (graphDim T) false ++
--           toBits ((selected P (select E w.toBool (graphOfBits (u.take (graphDim T))))).mapOfPrefix r
--             (ofBits s (u.drop (graphDim T))) (ofBits s (y.drop (graphDim T))))
--   ```
--
--   **Formalization Note** `MIPRE.CL.Detyping.numbered_linear_content` is declared in `MIPRE/Foundations/CL/DetypingProgQueries.lean`, lines 97–107. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/CL/DetypingProgQueries.lean#L97-L107

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries

open MIPRE
open MIPRE.CL
open MIPRE.CL.Detyping
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem MIPRE.CL.Detyping.numbered_linear_content {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (r : ℕ)
    (u y : Cost.BitStr) (hu : u.length = graphDim T + s) (hy : y.length = graphDim T + s) :
    toBits ((numbered E w P).mapOfPrefix (r + 2)
      (ofBits (graphDim T + s) u) (ofBits (graphDim T + s) y)) =
      List.replicate (graphDim T) false ++
        toBits ((selected P (select E w.toBool (graphOfBits (u.take (graphDim T))))).mapOfPrefix r
          (ofBits s (u.drop (graphDim T))) (ofBits s (y.drop (graphDim T)))) := by sorry
