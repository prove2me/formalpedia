-- Prove2me | Theorems.hex_ed.hex_23.Thm_BrandaoWitnessEnt_eq_83
-- name    : BrandaoWitnessEnt.eq_83
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:21.955165+00:00
-- url     : https://prove2.me/theorems/ed230eed-0f96-5d81-920b-0ca91004383b
-- title:
--   Eq. (83) (corrected: false as printed for $d\ge3$; the item states the counterexamples)
-- statement:
--   For every $d\ge3$ there is $F\in[0,1]$ such that the isotropic state $\rho_F=\frac{1-F}{d^2-1}(I-P^+)+FP^+$ on $\mathbb C^d\otimes\mathbb C^d$ satisfies
--   $$E_F(\rho_F)<(\log d-1)\Big(F-\frac1d\Big)$$
--   (natural logarithm). So the printed bound (83) is false for every $d\ge3$.
--
--   Differences from the source:
--   - correction: E_F(ρ_F) ≥ (log d − 1)(F − 1/d) (83) for the isotropic states → for every d ≥ 3 some F ∈ [0, 1] violates it; reason: with the Terhal–Vollbrecht convex-hull formula the bound fails slightly above F = 1/d: natural log, d = 4 at F ≈ 0.267 (deficit 0.0028) and d = 20 at F ≈ 0.082 (deficit 0.024); log₂, d = 3 at F ≈ 0.356 (deficit 0.0057). Reason: E_F(ρ_F) is o(F − 1/d) as F ↓ 1/d (γ(F) has zero derivative at F = 1/d), while the right side is linear with positive slope log d − 1 for d ≥ 3. No source-backed repair exists. Restricting to F ∈ [4(d − 1)/d², 1], the range of (82), would add an unverified premise
--   - reading: log (base not stated) → natural logarithm; reason: the failure for d ≥ 3 holds in either base (for d = 2 it fails only with the natural logarithm, at F < 1/2)
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (83), p. 13

import Mathlib
import Definitions.hex_bf.hex_71.Def_BrandaoWitnessEnt_Teleportation
import Definitions.hex_7f.hex_56.Def_BrandaoWitnessEnt_Formation

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (83)** (p. 13), corrected: false as printed; the item states the counterexamples. For
every `d ≥ 3` there is `F ∈ [0, 1]` such that the isotropic state
`ρ_F = (1 − F)/(d² − 1)(I − P⁺) + F P⁺` violates `E_F(ρ_F) ≥ (log d − 1)(F − 1/d)` (natural
logarithm). -/
theorem eq_83 :
    ∀ d : ℕ, 3 ≤ d → ∃ F : ℝ, 0 ≤ F ∧ F ≤ 1 ∧
      EF (isotropicF d F) < (Real.log d - 1) * (F - 1 / d) := by sorry

end BrandaoWitnessEnt
