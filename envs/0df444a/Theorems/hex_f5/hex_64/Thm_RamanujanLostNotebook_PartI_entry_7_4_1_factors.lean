-- Prove2me | Theorems.hex_f5.hex_64.Thm_RamanujanLostNotebook_PartI_entry_7_4_1_factors
-- name    : RamanujanLostNotebook.PartI.entry_7_4_1_factors
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:12:53.553759+00:00
-- url     : https://prove2.me/theorems/f564bea7-dc1e-4c65-99d7-e241dd672750
-- title:
--   All-orders R expansion and regular coefficient factors
-- statement:
--   Differs from the printed source: we interpret the all-orders factor assertion by right-hand coefficient limits and require a continuous quotient on real a>−1/4; the printed ellipsis gives no coefficient definition. Differs from the printed source: we state real a>−1/4, where √(1+4a)>0 is the root the book selects by positivity on p.193; the leading factor is written 2/(1+√(1+4a)), which includes its removable value 1 at a=0. At a=−1/4 the coefficients are singular. For a<−1/4 the unrestricted reading is refuted (a=−2: finite convergents are real, the printed leading value is nonreal). Complex parameters are not stated. The normalized logarithm of R(a,e^{-x}) has an all-orders right-hand Poincare expansion on a>−1/4. Each coefficient from degree two has a(1−a) as a factor with a continuous quotient on this domain. Coefficients are extracted from the continued-fraction logarithm, rather than chosen freely to satisfy the factor claim. R(a,e^{−x}) is the limit of 1/(1+a e^{−x}/(1+a e^{−2x}/(1+…))). Set ρ(a)=2/(1+√(1+4a)) and H_R=log(R/ρ). For H=H_R, c_n(a) is obtained successively as lim_{x→0+}(H(a,x)−∑_{j=0}^{n−1}c_j(a)x^j)/x^n. The claim includes c₀=0 through the all-orders expansion and requires c_n=a(1−a)d_n with d_n continuous on (−1/4,∞). Coordinator ruling (2026-10-09), item 1 CLOSED: the unrestricted complex analytic reading of R in (7.4.1), p.193/PDF 200, and (7.4.10), p.194/PDF 201, fails at a=−2. Every defined finite R convergent is real. Whenever the continued-fraction limits exist for x>0 near zero, they are real and cannot tend as x→0+ to either printed square-root leading value (1 ± i√7)/4, which is nonreal. Failure of those continued-fraction limits to exist would also defeat the unrestricted analytic assertion. This also defeats an analytic all-orders expansion with that leading term, but does not refute formal coefficient identities. The ruling also cites the separate cubic C(−2,e^{−x}) counterexample from excluded Theorem 7.4.1, p.195/PDF 202: at x=0.04,0.02,0.01 its recorded finite values are about 0.5136,0.5067,0.5034, while the printed cubic model gives about −1.0268,−1.0134,−1.0067. These are C values, not R evaluations. Positive C finite tails make any finite limit nonnegative, contrary to the printed leading value −1. Finite samples alone prove neither convergence nor asymptotics or a maximal complex domain. The displayed real a>−1/4 proposition is a separate corrected real claim; the generic formal Entry companion is separate support and supplies no analytic bridge.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we interpret the all-orders factor assertion by right-hand coefficient limits and require a continuous quotient on real a>−1/4; the printed ellipsis gives no coefficient definition. Differs from the printed source: we state real a>−1/4, where √(1+4a)>0 is the root the book selects by positivity on p.193; the leading factor is written 2/(1+√(1+4a)), which includes its removable value 1 at a=0. At a=−1/4 the coefficients are singular. For a<−1/4 the unrestricted reading is refuted (a=−2: finite convergents are real, the printed leading value is nonreal). Complex parameters are not stated. Coordinator ruling (2026-10-09), item 1 CLOSED: the unrestricted complex analytic reading of R in (7.4.1), p.193/PDF 200, and (7.4.10), p.194/PDF 201, fails at a=−2. Every defined finite R convergent is real. Whenever the continued-fraction limits exist for x>0 near zero, they are real and cannot tend as x→0+ to either printed square-root leading value (1 ± i√7)/4, which is nonreal. Failure of those continued-fraction limits to exist would also defeat the unrestricted analytic assertion. This also defeats an analytic all-orders expansion with that leading term, but does not refute formal coefficient identities. The ruling also cites the separate cubic C(−2,e^{−x}) counterexample from excluded Theorem 7.4.1, p.195/PDF 202: at x=0.04,0.02,0.01 its recorded finite values are about 0.5136,0.5067,0.5034, while the printed cubic model gives about −1.0268,−1.0134,−1.0067. These are C values, not R evaluations. Positive C finite tails make any finite limit nonnegative, contrary to the printed leading value −1. Finite samples alone prove neither convergence nor asymptotics or a maximal complex domain. The displayed real a>−1/4 proposition is a separate corrected real claim; the generic formal Entry companion is separate support and supplies no analytic bridge.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.4.1, p. 193, qualitative assertion after the display.

import Mathlib
import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_a3.hex_4a.Def_RamanujanLostNotebook_PartI_ch07_ch07CoefficientOf
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_5d.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Leading
import Definitions.hex_52.hex_a7.Def_RamanujanLostNotebook_PartI_ch07_ch07RLog
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
import Definitions.hex_ff.hex_48.Def_RamanujanLostNotebook_PartI_ch07_ch07Residual
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem entry_7_4_1_factors :
    (∀ a : ℝ, -1 / 4 < a → (∀ x : ℝ, 0 < x → 0 < ch07RR a x ∧
      ch07CFConverges (ch07RRNumerator a x) (fun _ => 1) ((ch07RR a x : ℝ) : ℂ))) ∧
    (∀ a : ℝ, -1 / 4 < a → ∀ N : ℕ, 1 ≤ N →
      (fun x : ℝ => ch07RLog a x -
        ∑ n ∈ Finset.Icc 1 N, ch07CoefficientOf (ch07RLog a) n * x ^ n)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ N)) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ d : ℝ → ℝ,
      ContinuousOn d (Set.Ioi (-1 / 4)) ∧
      ∀ a : ℝ, -1 / 4 < a → ch07CoefficientOf (ch07RLog a) n = a * (1 - a) * d a := by sorry
end RamanujanLostNotebook.PartI
