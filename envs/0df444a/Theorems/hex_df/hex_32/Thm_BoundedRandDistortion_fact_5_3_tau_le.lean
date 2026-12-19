-- Prove2me | Theorems.hex_df.hex_32.Thm_BoundedRandDistortion_fact_5_3_tau_le
-- name    : BoundedRandDistortion.fact_5_3_tau_le
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:04.661166+00:00
-- url     : https://prove2.me/theorems/df320353-f89d-5476-90ae-81fa1945b358
-- title:
--   Fact 5.3 — $\tau\le5R$
-- statement:
--   Let $\varepsilon\ge0$ and let $D$ be an $\varepsilon^2$-RepApx Maximal Lottery. For every biased metric: $\tau\le5R$.
--
--   Differences from the source:
--   - generalization: Section 5 assumes ε < 1/√10 → only 0 ≤ ε; reason: the proof uses only Theorem 4.1 on Supp(D) ⊆ Supp(D_ML) and the definition of τ; it specialises to ε < 1/√10
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Fact 5.3, p. 24 (PDF 26)

import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_dc.hex_e6.Def_BoundedRandDistortion_tau

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Fact 5.3 (PDF p. 26). For `ε ≥ 0`, an `ε²`-RepApx Maximal Lottery `D` and any biased
metric: `τ ≤ 5R`. -/
theorem fact_5_3_tau_le {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (ε : ℝ) (hε0 : 0 ≤ ε) (D : C → ℝ)
    (hD : IsRepApxMaximalLottery E (ε ^ 2) D) :
    tau B D ε ≤ 5 * Rint E B := by sorry

end BoundedRandDistortion
