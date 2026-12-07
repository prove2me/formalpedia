-- Prove2me | Theorems.hex_eb.hex_c1.Thm_CityHBS2_mss_wots
-- name    : CityHBS2.mss_wots
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:06.874569+00:00
-- url     : https://prove2.me/theorems/ebc1dabf-082e-5b0a-a788-ed801dd2973f
-- title:
--   Merkle–Winternitz signatures from a one-way permutation and collision resistance
-- statement:
--   For the $2^d$-leaf Merkle signature scheme over Winternitz one-time keys (parameters as in the Winternitz theorem: $f$ a bijection, $w\ge 2$, $\ell_2 \ge 1$, $\ell_1(w-1)<w^{\ell_2}$, $L=\ell_1+\ell_2$), with node hash $h : Y\times Y\to Y$ and leaf hash $g$, every adaptive forger $\mathcal{A}$ satisfies
--
--   $$\mathrm{Adv}^{\mathrm{Merkle}}(\mathcal{A}) \le 2^d\cdot L\cdot w\cdot \mathrm{Adv}^{\mathrm{inv}}_f\big(\mathcal{R}_{\mathrm{wots}}(\mathcal{R}_{\mathrm{ots}}(\mathcal{A}))\big) + \mathrm{Adv}^{\mathrm{cr}}(\mathcal{R}_{\mathrm{cr}}(\mathcal{A})),$$
--
--   with the fixed reductions `wotsRed`, `CityHBS.otsRed` and `CityHBS.crRed`. This is the security of the classic Merkle signature scheme with Winternitz one-time signatures (the core of XMSS/LMS) from a one-way permutation and collision resistance.
-- source:
--   https://doi.org/10.1007/0-387-34805-0_21

import Definitions.hex_58.hex_65.Def_CityHBS2
import Mathlib

open CityHBS

namespace CityHBS2

theorem mss_wots {X : Type} [Fintype X] [Nonempty X] (f : X → X)
    (hf : Function.Bijective f) (w ℓ₁ ℓ₂ : ℕ) [NeZero w] [NeZero ℓ₂] (hw : 2 ≤ w)
    (hcs : ℓ₁ * (w - 1) < w ^ ℓ₂) {Y : Type} [DecidableEq Y] (d : ℕ) (h : Y → Y → Y)
    (g : (Fin (ℓ₁ + ℓ₂) → X) → Y) (A : MForger (wots f w ℓ₁ ℓ₂) (Y := Y) d) :
    advMerkle h g A ≤
      2 ^ d * ((ℓ₁ + ℓ₂) * w * advInv f (wotsRed f w ℓ₁ ℓ₂ (otsRed h g A))) +
        advCR h g A := by sorry

end CityHBS2
