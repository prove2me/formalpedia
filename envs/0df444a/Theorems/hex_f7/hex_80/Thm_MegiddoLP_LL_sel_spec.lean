-- Prove2me | Theorems.hex_f7.hex_80.Thm_MegiddoLP_LL_sel_spec
-- name    : MegiddoLP.LL.sel_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:06:11.811469+00:00
-- url     : https://prove2.me/theorems/f7805a22-fe82-575f-8fdc-c99bc5a79ab1
-- title:
--   Linear-time selection program
-- statement:
--   **Linear-time selection in the list language.**
--
--   There are programs `sel b Y k r` of the list language `MegiddoLP_LL`, a size $\mathrm{sz}$, a row width $w$ and a constant $C$, with the following properties.
--
--   1. `sel b Y k r` is well formed for row width $\ge w$ when $[b,b+\mathrm{sz})$ and $Y$ lie in the variable range, and it writes only indices in $[b,b+\mathrm{sz})$ and the result scalar $r$.
--   2. If the list $Y$ is nonempty and the scalar $k$ holds an integer $k_0$ with $1\le k_0\le |Y|$ (with $Y,k,r<b$), then the program terminates with cost at most $C(|Y|+1)$ and stores in $r$ a $k_0$-th smallest value of the first entries of the rows of $Y$.
--
--   This is the Blum–Floyd–Pratt–Rivest–Tarjan selection algorithm. Median finding in linear time is the basic subroutine of every step of Megiddo's multidimensional search.
--
--   **Formalization Note.** The contract `SelOK` is defined in `Definitions.Def_MegiddoLP_LL_Spec`.
-- source:
--   Blum, Floyd, Pratt, Rivest, Tarjan, Time bounds for selection, JCSS 7 (1973); used in N. Megiddo, Linear Programming in Linear Time When the Dimension Is Fixed, J. ACM 31(1) 1984, https://doi.org/10.1145/2422.322418, Section 2.

import Definitions.hex_21.hex_6e.Def_MegiddoLP_LL_Spec

namespace MegiddoLP.LL
theorem sel_spec : ∃ (sel : ℕ → ℕ → ℕ → ℕ → OS) (sz w C : ℕ), SelOK sel sz w C := by sorry
end MegiddoLP.LL
