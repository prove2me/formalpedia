-- Prove2me | Theorems.hex_fc.hex_24.Thm_RamanujanLostNotebook_PartI_entry_14_3_4
-- name    : RamanujanLostNotebook.PartI.entry_14_3_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:48:34.849406+00:00
-- url     : https://prove2.me/theorems/fc241f1c-cabe-4b21-afaf-95735c274082
-- title:
--   Two-point integral for the psi ratio at squared base
-- statement:
--   Differs from the printed source: Entry 14.3.4 (p.316) has an indefinite integral. We state the equivalent identity between arbitrary q,q₀∈(0,1), retaining ψ(−q₀)/ψ(q₀²) and the positive eighth root of q/q₀. This normalization is ours; the divergent integral to 1 mentioned on p.317 is not used as a finite value. The independent pre-compile audit confirms this normalization: residual −1.02e−56 at (q,q₀)=(0.2,0.3), −2.55e−57 at (0.55,0.65), and zero when q=q₀=0.3 (55-digit working precision; numerical evidence, not a proof).
--   For all q,q₀∈(0,1), ψ(−q)/ψ(q²)=ψ(−q₀)/ψ(q₀²) (q/q₀)^(1/8) exp(−(1/8)∫_{q₀}^q φ(t)⁴ dt/t). The denominators are nonzero and the integral exists.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Entry 14.3.4 (p.316) has an indefinite integral. We state the equivalent identity between arbitrary q,q₀∈(0,1), retaining ψ(−q₀)/ψ(q₀²) and the positive eighth root of q/q₀. This normalization is ours; the divergent integral to 1 mentioned on p.317 is not used as a finite value. The independent pre-compile audit confirms this normalization: residual −1.02e−56 at (q,q₀)=(0.2,0.3), −2.55e−57 at (0.55,0.65), and zero when q=q₀=0.3 (55-digit working precision; numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.4, p. 316.

import Mathlib
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_14_3_4 (q q₀ : ℝ) (h0 : 0 < q) (h1 : q < 1) (h00 : 0 < q₀) (h01 : q₀ < 1) :
    (thetaPsi ((q : ℂ) ^ 2)).re ≠ 0 ∧
    (thetaPsi ((q₀ : ℂ) ^ 2)).re ≠ 0 ∧
    IntervalIntegrable (fun t : ℝ => (thetaPhi (t : ℂ)).re ^ 4 / t) MeasureTheory.volume q₀ q ∧
    (thetaPsi (-(q : ℂ))).re / (thetaPsi ((q : ℂ) ^ 2)).re =
      (thetaPsi (-(q₀ : ℂ))).re / (thetaPsi ((q₀ : ℂ) ^ 2)).re *
        Real.rpow (q / q₀) (1 / 8 : ℝ) *
        Real.exp (-(1 / 8 : ℝ) * ∫ t in q₀..q, (thetaPhi (t : ℂ)).re ^ 4 / t) := by sorry
end RamanujanLostNotebook.PartI
