-- Prove2me | Theorems.hex_f4.hex_b8.Thm_RamanujanLostNotebook_PartI_entry_7_4_1_prefix
-- name    : RamanujanLostNotebook.PartI.entry_7_4_1_prefix
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:09:31.247149+00:00
-- url     : https://prove2.me/theorems/f4b8acee-176d-4bbd-bba3-113e8f6f1a68
-- title:
--   Generalized Rogers–Ramanujan cubic exponent
-- statement:
--   Differs from the printed source: we state real a>−1/4, where √(1+4a)>0 is the root the book selects by positivity on p.193; the leading factor is written 2/(1+√(1+4a)), which includes its removable value 1 at a=0. At a=−1/4 the coefficients are singular. For a<−1/4 the unrestricted reading is refuted (a=−2: finite convergents are real, the printed leading value is nonreal). Complex parameters are not stated. For each real a>−1/4 the generalized Rogers–Ramanujan fraction converges positively for x>0. After division by its positive-root leading factor, its logarithm differs from the three printed exponent terms by o(x³). R(a,e^{−x}) is the limit of 1/(1+a e^{−x}/(1+a e^{−2x}/(1+…))). Set ρ(a)=2/(1+√(1+4a)) and H_R=log(R/ρ). The cubic prefix is a x/(1+4a)−a(1−a)x²/(2(1+4a)^{5/2})+a(1−a)(1−14a)x³/(6(1+4a)^4). Coordinator ruling (2026-10-09), item 1 CLOSED: the unrestricted complex analytic reading of R in (7.4.1), p.193/PDF 200, and (7.4.10), p.194/PDF 201, fails at a=−2. Every defined finite R convergent is real. Whenever the continued-fraction limits exist for x>0 near zero, they are real and cannot tend as x→0+ to either printed square-root leading value (1 ± i√7)/4, which is nonreal. Failure of those continued-fraction limits to exist would also defeat the unrestricted analytic assertion. This also defeats an analytic all-orders expansion with that leading term, but does not refute formal coefficient identities. The ruling also cites the separate cubic C(−2,e^{−x}) counterexample from excluded Theorem 7.4.1, p.195/PDF 202: at x=0.04,0.02,0.01 its recorded finite values are about 0.5136,0.5067,0.5034, while the printed cubic model gives about −1.0268,−1.0134,−1.0067. These are C values, not R evaluations. Positive C finite tails make any finite limit nonnegative, contrary to the printed leading value −1. Finite samples alone prove neither convergence nor asymptotics or a maximal complex domain. The displayed real a>−1/4 proposition is a separate corrected real claim; the generic formal Entry companion is separate support and supplies no analytic bridge.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we state real a>−1/4, where √(1+4a)>0 is the root the book selects by positivity on p.193; the leading factor is written 2/(1+√(1+4a)), which includes its removable value 1 at a=0. At a=−1/4 the coefficients are singular. For a<−1/4 the unrestricted reading is refuted (a=−2: finite convergents are real, the printed leading value is nonreal). Complex parameters are not stated. Coordinator ruling (2026-10-09), item 1 CLOSED: the unrestricted complex analytic reading of R in (7.4.1), p.193/PDF 200, and (7.4.10), p.194/PDF 201, fails at a=−2. Every defined finite R convergent is real. Whenever the continued-fraction limits exist for x>0 near zero, they are real and cannot tend as x→0+ to either printed square-root leading value (1 ± i√7)/4, which is nonreal. Failure of those continued-fraction limits to exist would also defeat the unrestricted analytic assertion. This also defeats an analytic all-orders expansion with that leading term, but does not refute formal coefficient identities. The ruling also cites the separate cubic C(−2,e^{−x}) counterexample from excluded Theorem 7.4.1, p.195/PDF 202: at x=0.04,0.02,0.01 its recorded finite values are about 0.5136,0.5067,0.5034, while the printed cubic model gives about −1.0268,−1.0134,−1.0067. These are C values, not R evaluations. Positive C finite tails make any finite limit nonnegative, contrary to the printed leading value −1. Finite samples alone prove neither convergence nor asymptotics or a maximal complex domain. The displayed real a>−1/4 proposition is a separate corrected real claim; the generic formal Entry companion is separate support and supplies no analytic bridge.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.4.1, p. 193, eq. (7.4.1).

import Mathlib
import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_5d.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Leading
import Definitions.hex_52.hex_a7.Def_RamanujanLostNotebook_PartI_ch07_ch07RLog
import Definitions.hex_79.hex_d2.Def_RamanujanLostNotebook_PartI_ch07_ch07RPrefix
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem entry_7_4_1_prefix (a : ℝ) (ha : -1 / 4 < a) :
    (∀ x : ℝ, 0 < x → 0 < ch07RR a x ∧
      ch07CFConverges (ch07RRNumerator a x) (fun _ => 1) ((ch07RR a x : ℝ) : ℂ)) ∧
    (fun x : ℝ => ch07RLog a x - ch07RPrefix a x)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ 3) := by sorry
end RamanujanLostNotebook.PartI
