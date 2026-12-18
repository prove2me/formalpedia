-- Prove2me | Theorems.hex_f5.hex_40.Thm_GongMSD_construction_5_11
-- name    : GongMSD.construction_5_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:14.1343+00:00
-- url     : https://prove2.me/theorems/f54018a8-88b1-540a-8be2-b83fa96c0c0f
-- title:
--   Construction 5.11 — $64T\to\mathbb F_4$-qudit CCZ at $d=4$ from the code of Construction 5.10
-- statement:
--   In the code of Construction 5.10, with the first two wires (the $x^3$-rows of $\beta_1,\beta_2$) set to $|0\rangle$, transversal $T$ implements, up to Clifford corrections, the $\mathbb F_4$-qudit CCZ $(-1)^{\mathrm{tr}(z_1z_2z_3)}$ (Fig. 4(a)) on the six remaining logicals, grouped as $z_1=w_1\omega+w_0\omega^2$, $z_2=w_2\omega+w_3\omega^2$, $z_3=w_6\omega+w_7\omega^2$ ($w_a$ the variable of binary row $a$: rows 0-3 from $xy$, rows 6, 7 the last two $x^3$-rows); the Z-distance is $4$.
--
--   Differences from the source:
--   - reading: "the last six CCZ gates on the last six logicals form an $\mathbb F_4$ qudit CCZ gate" → the purged exponent equals the $(\omega,\omega^2)$-expanded $\mathbb F_4$-CCZ exponent under an explicit grouping of the six wires, up to Clifford corrections; reason: evidence/chk_511.py finds this grouping (12 equivalent ones)
--   - reading: $d=4$ → Z-distance $4$; reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 5.11, p. 50

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open Classical in
/-- **Construction 5.11** (`64T → F_4`-qudit `CCZ` at `d = 4`; arXiv:2608.09727v1, p. 50). In the code
of Construction 5.10, with the first two wires (`x³`-rows 4, 5) set to `0`, transversal `T` implements,
up to Clifford corrections, the `F_4`-qudit `CCZ` `(-1)^{tr(z_1z_2z_3)}` (Fig. 4(a)) on the six
remaining logicals, grouped as `z_1 = w_1ω + w_0ω²`, `z_2 = w_2ω + w_3ω²`, `z_3 = w_6ω + w_7ω²`
(`ω` a root of `ω² = ω + 1` in `F_4 ⊆ F_16`, `w_a` the logical variable of row `a`); its Z-distance
is `4`. -/
theorem construction_5_11 (α : BinField 4) (hα : α ^ 4 = α + 1) (ω : BinField 2)
    (hω : ω ^ 2 = ω + 1) :
    ImplementsUpToClifford 8
      (fun z => tExponent (fun _ => 1) (mat510 α) (fun a => if a.val = 4 ∨ a.val = 5 then 0 else z a))
      (fun z =>
        let v : Fin 3 → BinField 2 := ![bitsVal ![ω, ω ^ 2] ![z 1, z 0], bitsVal ![ω, ω ^ 2] ![z 2, z 3],
          bitsVal ![ω, ω ^ 2] ![z 6, z 7]]
        4 * liftBit 8 (tr (v 0 * v 1 * v 2))) ∧
    zDistance (mat510 α) 8 = 4 := by sorry

end GongMSD
