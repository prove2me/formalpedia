-- Prove2me | Theorems.hex_e5.hex_e5.Thm_IntConeFPT_lemma_5_lex_lp_prep_writer
-- name    : IntConeFPT.lemma_5_lex_lp_prep_writer
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-11-26T13:41:33.840303+00:00
-- url     : https://prove2.me/theorems/e5e5406c-bf60-4d90-a5bd-f9115764600f
-- title:
--   Lemma 5, input writer — move the query before the instance and prefix the dimensions
-- statement:
--   There are a constant $C$ and a deterministic algorithm that, for every valid instance $I$, type $t$, residue $r$ and rational query $(z,w,n)$, rewrites the input
--   $$\mathrm{enc}(I,t,r)\ \mathrm{enc}(z)\ \mathrm{enc}(w)\ \mathrm{enc}(n)$$
--   into
--   $$\mathrm{enc}(d)\ \mathrm{enc}(k)\ \mathrm{enc}(z)\ \mathrm{enc}(w)\ \mathrm{enc}(n)\ \mathrm{enc}(I,t,r)$$
--   within $(L+2)^C$ steps, where $L$ is the input length.
--
--   This is the format change between the call of Lemma 5's linear-programming stage and the generic column-generation procedure `IntConeFPT.lex_column_generation`. That procedure reads the dimensions and the query first and treats the instance as an opaque context word passed to the pricing oracle. The algorithm parses the self-delimiting encoding of $(I,t,r)$ to locate the query.
--
--   **Formalization Note.** Input `encLocal I t r ++ encVec z ++ encVec w ++ encRat n ++ [3]`, output `encNat d ++ [3] ++ encNat k ++ [3] ++ encVec z ++ encVec w ++ encRat n ++ [3] ++ encLocal I t r`, in the mission's `Machine`/`RunsWithin` model.
-- source:
--   Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), proof of Lemma 5, Section B.1, p.35 (bookkeeping between the oracle input (I, t, r, z, w, n) and the LP procedure)

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_d9.hex_2f.Def_OnlineCRS_Combine_encInt
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_bd.hex_d4.Def_OnlineCRS_Combine_encVec
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation

open OnlineCRS.Combine

namespace IntConeFPT

theorem lemma_5_lex_lp_prep_writer :
    ∃ C : ℕ, ∃ W : Machine, ∀ I : Instance, I.Valid →
      ∀ (t : Fin I.τ) (r : Residue I.d) (z : Fin I.d → ℚ) (w : Fin I.k → ℚ) (n : ℚ),
        let inp := encLocal I t r ++ encVec z ++ encVec w ++ encRat n ++ [3]
        RunsWithin W inp
          (encNat I.d ++ [3] ++ encNat I.k ++ [3] ++ encVec z ++ encVec w ++ encRat n ++ [3] ++
            encLocal I t r)
          (((inp.length : ℝ) + 2) ^ C) := by sorry

end IntConeFPT
