-- Prove2me | Theorems.hex_f3.hex_f4.Thm_OnlineSelfishLB_lqMech_arrival_polytime
-- name    : OnlineSelfishLB.lqMech_arrival_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:31:33.776266+00:00
-- url     : https://prove2.me/theorems/f3f41cc2-2e06-524d-85d4-42ee43e36777
-- title:
--   Polynomial-time arrival program for the $\ell_q$ mechanism
-- statement:
--   Let $a\ge d\ge 1$ be natural numbers, let $\gamma=a/d$, and let $\mathrm{top}$ be either flag. Write $F_m=\mathrm{lqMech}(\gamma,d,\mathrm{top})$ for the $\ell_q$ mechanism on $m$ machines: speeds are rounded to powers of $2^d$, machine $i$ gets the weight $\bar s_i^{\gamma}$, the allocation is the certified-guess level rule, and jobs pay Myerson fees.
--
--   There are a program $P_a$ of the log-cost rational RAM and constants $C,K$ such that, for every $m\ge 1$, every arriving job $j$ and all positive rational reports (speeds $b$, sizes $p_0,\dots,p_j$, and the machines of the earlier jobs), on the input code $x=\mathrm{arrivalCode}(m,j,b,p,\mathrm{past})$:
--
--   1. $P_a$ halts with probability one over the fair coins;
--   2. every halting run outputs the code of a pair (machine $i$, rational fee $Q$);
--   3. the output machine equals $i$ with probability exactly $\mathrm{alloc}_i$ of $F_m$;
--   4. the realized fee is integrable and its mean is the Myerson fee of $F_m$;
--   5. the expected bit cost satisfies
--   $$\mathbb E[\mathrm{bitCost}(P_a,x)]\le C\,(|x|+1)^K .$$
--
--   This is the arrival half of the polynomial-time implementation of $F_m$ (the arrival clause of `IsPolyTimeImpl`).
--
--   **Formalization Note** The constants $C,K$ may depend on $a$ and $d$ but not on $m$, $j$ or the reports. The cost model is the published `BlottoFPTAS.Main.BitRAM`.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 2 (p. 17), Section 4.3 (pp. 16-17) and Section B.3 (p. 29); mechanism: platform definition OnlineSelfishLB_LqMech (variant of Algorithm 3); cost model: platform definitions BlottoFPTAS_Main_BitRAM and OnlineSelfishLB_PolyTime.

import Mathlib
import Definitions.hex_0a.hex_e0.Def_OnlineSelfishLB_LqMech
import Definitions.hex_a1.hex_06.Def_OnlineSelfishLB_PolyTime

namespace OnlineSelfishLB

open BlottoFPTAS.Main.BitRAM MeasureTheory

/-- The arrival clause of `IsPolyTimeImpl` for `lqMech (a/d) d top`: one program of the log-cost
rational RAM samples the machine of each arriving job with the law of the allocation, charges a
rational fee whose mean is the Myerson fee, and runs in polynomial expected bit time. -/
theorem lqMech_arrival_polytime :
    ∀ (a d : ℕ), 1 ≤ d → d ≤ a → ∀ top : Bool,
      ∃ (Pa : Program) (C K : ℕ), ∀ m : ℕ, 0 < m →
        ∀ (j : ℕ) (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m),
          (∀ i, 0 < b i) → (∀ k, 0 < pre k) →
            (∀ᵐ ω ∂coinTape, Halts Pa (arrivalCode m j b pre past) ω) ∧
            (∀ ω, Halts Pa (arrivalCode m j b pre past) ω →
              (decodeArrival m (output Pa (arrivalCode m j b pre past) ω)).isSome) ∧
            (∀ i : Fin m,
              coinTape {ω | (decodeArrival m (output Pa (arrivalCode m j b pre past) ω)).map
                  Prod.fst = some i} =
                ENNReal.ofReal ((lqMech ((a : ℝ) / d) d top m).alg.alloc (fun i => (b i : ℝ)) j
                  (fun k => (pre k : ℝ)) past i)) ∧
            Integrable (fun ω => realizedFee m (output Pa (arrivalCode m j b pre past) ω))
              coinTape ∧
            ∫ ω, realizedFee m (output Pa (arrivalCode m j b pre past) ω) ∂coinTape =
              (lqMech ((a : ℝ) / d) d top m).fee (fun i => (b i : ℝ)) j (fun k => (pre k : ℝ))
                past ∧
            ∫⁻ ω, bitCostE Pa (arrivalCode m j b pre past) ω ∂coinTape ≤
              (C : ENNReal) * (((arrivalCode m j b pre past).length : ENNReal) + 1) ^ K := by sorry

end OnlineSelfishLB
