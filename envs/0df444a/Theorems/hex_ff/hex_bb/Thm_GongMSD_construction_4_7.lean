-- Prove2me | Theorems.hex_ff.hex_bb.Thm_GongMSD_construction_4_7
-- name    : GongMSD.construction_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:05.44021+00:00
-- url     : https://prove2.me/theorems/ffbbfa11-1173-5c75-8ca3-b425b67c9f4b
-- title:
--   Construction 4.7 — $14CCZ\to4CCZ$ at $d=2$: the doubled RS matrix (51)
-- statement:
--   For every $\alpha\in\mathbb F_8$ with $\alpha^3=\alpha+1$, the matrix (51): $\mathrm{ev}(x^2),\mathrm{ev}(x)$ on $(\alpha,\dots,\alpha^6,1)$ in columns 1-7, the same in columns 8-14, and the all-ones row is an X-generator matrix with $4$ logical rows, satisfies Eq. (41), and has Z-distance $2$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_8=\mathbb F_2(\alpha)$, $\alpha^3=\alpha+1$ → every $\alpha\in$ `GaloisField 2 3` with $\alpha^3=\alpha+1$; reason: all such roots are Frobenius conjugates; the statement holds for the paper's root
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.7, p. 28

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.7** (`14CCZ → 4CCZ` at `d = 2`, p. 28, matrix (51); arXiv:2608.09727v1). For every `α ∈ F_8` with `α³ = α + 1`, matrix (51). The matrix is an X-generator
matrix with `4` logical rows, satisfies Eq. (41), and has Z-distance `2`. -/
theorem construction_4_7 (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat47 α) 4 ∧ Eq41 (mat47 α) 4 ∧ zDistance (mat47 α) 4 = 2 := by sorry

end GongMSD
