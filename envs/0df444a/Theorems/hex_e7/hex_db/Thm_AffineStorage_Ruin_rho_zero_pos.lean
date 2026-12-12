-- Prove2me | Theorems.hex_e7.hex_db.Thm_AffineStorage_Ruin_rho_zero_pos
-- name    : AffineStorage.Ruin.rho_zero_pos
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-12T03:29:52.269878+00:00
-- url     : https://prove2.me/theorems/e7dbf316-624c-59cb-8455-f887fb9ea410
-- title:
--   Positivity of the ruin probability at zero initial capital
-- statement:
--   With zero initial capital the ruin probability is strictly positive: $\varrho(0)>0$.
--
--   This is the second strict conjunct of `AffineStorage.Ruin.phi_infty_eq_rho_zero`. The argument: on a jump-free initial interval $[0,\min(T^+_0,T^-_0)]$ the surplus follows the deterministic flow $X_s=(p/r)(e^{rs}-1)$, so a claim arriving at time $t$ with size $y>(p/r)(e^{rt}-1)$ forces $X_t<0$ and hence ruin; the two interarrival times exceeding $t$ have positive probability $e^{-\lambda_+ t}e^{-\lambda_- t}>0$ (independence plus the exponential tails), and the claim-size law puts positive mass above any level since $\int_{(0,\infty)}d=1$ with $d\ge 0$ (an integral-to-measure bridge for the claim law $\mathrm{volume.withDensity}\,(\mathrm{ofReal}\circ d)$). Positivity of the $\omega$-integral then needs measurability of $\{\tau_0<s\}$ (the `rho_measurable` child).
-- source:
--   Boxma and Mandjes (2021), Affine storage and insurance risk models, §2; regularity facts required by the Laplace-transform reduction of AffineStorage.Ruin.phi_infty_eq_rho_zero (see actuarial_work/storage/attempt_phi/REPORT.md §§3-5)

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

theorem rho_zero_pos (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    0 < rho B P 0 := by sorry

end AffineStorage.Ruin
