-- Prove2me | Theorems.hex_eb.hex_75.Thm_CityCBC_ecbc_rf
-- name    : CityCBC.ecbc_rf
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:50:54.036661+00:00
-- url     : https://prove2.me/theorems/eb751b6f-09a2-5285-88cd-b6e69c405dd1
-- title:
--   ECBC over random functions is a PRF on all messages
-- statement:
--   A deterministic adaptive distinguisher making at most $q$ distinct queries of at most $\ell$ blocks (any lengths, including empty; no prefix condition) distinguishes $\mathrm{ecbc}(M) = \rho_2(\mathrm{cbc}_{\rho_1}(M))$, for independent uniform random functions $\rho_1, \rho_2 : G \to G$, from a uniform random function on messages with advantage at most $\frac{q(\ell+1)\,(q(\ell+1)-1)}{2|G|}$.
-- source:
--   Petrank–Rackoff 2000 (EMAC), https://doi.org/10.1007/s001450010009; Black–Rogaway 2005 (ECBC), https://doi.org/10.1007/s00145-004-0016-3

import Mathlib
import Definitions.hex_9a.hex_8b.Def_CityCBC

open CityCBC

/-- **ECBC over random functions is a PRF on all messages.** A distinguisher making at
most `q` distinct queries of at most `ℓ` blocks (any lengths, including empty, no
prefix-freeness needed) tells `ecbc ρ₁ ρ₂`, for independent uniform random functions
`ρ₁ ρ₂ : G → G`, from a uniform random function on messages with advantage at most
`q(ℓ+1) (q(ℓ+1) - 1) / (2 |G|)`. -/
theorem CityCBC.ecbc_rf {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q ℓ : ℕ} (D : Dist (Msg G ℓ) G) (hq : D.QueryBounded q) (hnr : NoRepeat D) :
    adv D (fun ρ : (G → G) × (G → G) => ecbc ρ.1 ρ.2) (fun R : Msg G ℓ → G => R)
      ≤ ((q * (ℓ + 1) : ℕ) : ℝ) * ((q * (ℓ + 1) : ℕ) - 1) / (2 * Fintype.card G) := by
  sorry
