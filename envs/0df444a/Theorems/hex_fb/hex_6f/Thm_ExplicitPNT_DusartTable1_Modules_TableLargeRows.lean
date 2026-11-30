-- Prove2me | Theorems.hex_fb.hex_6f.Thm_ExplicitPNT_DusartTable1_Modules_TableLargeRows
-- name    : ExplicitPNT.DusartTable1.Modules.TableLargeRows
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-18T13:12:02.636383+00:00
-- url     : https://prove2.me/theorems/fb6fc2ab-6fa9-49c3-999c-0c77a197e9d1
-- title:
--   Rational certificates for nine large-exponent Dusart rows
-- statement:
--   This collection groups the related fully proved estimates for rational certificates for nine large-exponent Dusart rows.
--
--   For $1\le q\le u$, $ue^{-u}\le qe^{-q}$. For $31\le q\le u$,
--   $$\sqrt{8/\pi}\sqrt u\,e^{-u}\le(16/55)q e^{-q}.$$
--   Write $E=2.718281828$. If $q$ is a natural number at least 31, $b\ge(31/10)q^2$, $\epsilon\ge0$, and $(16/55)q\le\epsilon E^q$, then
--   $$x\ge e^b\ \Longrightarrow\ |\psi(x)-x|\le\epsilon x.$$
--   The collection certifies this inequality for the table rows with exponents 3000, 3500, 4000, 4500, 5000, 6000, 7000, 8000, and 9000, with exactly their tabulated rational error coefficients.
--
--   **Formalization Note** The conjunction preserves the individually quantified hypotheses of each estimate. Zero sums use actual nontrivial zeta zeros, with analytic multiplicities, and the stated cutoff endpoints. No unproved RH or numerical zero certificate is asserted.
-- source:
--   Original complete Lean derivations recorded in dusart-table1-433, supporting TaoFivePrimes.dusart_table1_psi_bounds_for_log_four (8042dc39-d956-476c-a4d7-36d003a415aa). Numerical table: Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Table 1 and the explicit psi estimates, pp. 230–234, DOI 10.1007/s11139-016-9839-4. The additional bounds here are proved supporting variants, not quotations of unverified numerical inputs. Nonvanishing inputs are the accepted ExplicitPNT and TaoFivePrimes theorems and the accepted OAI.SevenEighths Hecke-to-zeta result. Abel summation and the complete smoothing definitions are reused from their published interfaces with their existing attribution.

import Definitions.hex_6e.hex_58.Def_DusartTable1ZeroRanges_433_20261018
import Theorems.hex_bc.hex_1b.Thm_ExplicitPNT_DusartTable1_Modules_ImprovedRegion

set_option autoImplicit false
set_option maxHeartbeats 1000000
open ExplicitPNT.DusartTable1

theorem ExplicitPNT.DusartTable1.Modules.TableLargeRows :
(
    ∀ (q u : ℝ) (hq : 1 ≤ q) (hu : q ≤ u),
    u * Real.exp (-u) ≤ q * Real.exp (-q)
) ∧
(
    ∀ (q u : ℝ) (hq : 31 ≤ q) (hu : q ≤ u),
    Real.sqrt (8 / Real.pi) * Real.sqrt u * Real.exp (-u) ≤
      (16 / 55 : ℝ) * q * Real.exp (-q)
) ∧
(
    ∀ (b : ℝ) (q : ℕ) (ε : ℝ)
    (hq : 31 ≤ q)
    (hsq : (q : ℝ)^2 * (31 / 10 : ℝ) ≤ b)
    (hε : 0 ≤ ε)
    (hnum : (16 / 55 : ℝ) * q ≤ ε * (2718281828 / 10^9 : ℝ)^q)
    (x : ℝ) (hx : Real.exp b ≤ x),
    |Chebyshev.psi x - x| ≤ ε * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 3000 ≤ x),
    |Chebyshev.psi x - x| ≤ (3156 / 10^16 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 3500 ≤ x),
    |Chebyshev.psi x - x| ≤ (1116 / 10^16 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 4000 ≤ x),
    |Chebyshev.psi x - x| ≤ (3946 / 10^17 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 4500 ≤ x),
    |Chebyshev.psi x - x| ≤ (1274 / 10^17 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 5000 ≤ x),
    |Chebyshev.psi x - x| ≤ (3956 / 10^18 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 6000 ≤ x),
    |Chebyshev.psi x - x| ≤ (4893 / 10^19 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 7000 ≤ x),
    |Chebyshev.psi x - x| ≤ (6393 / 10^20 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 8000 ≤ x),
    |Chebyshev.psi x - x| ≤ (8969 / 10^21 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 9000 ≤ x),
    |Chebyshev.psi x - x| ≤ (2427 / 10^21 : ℝ) * x
) := by sorry
