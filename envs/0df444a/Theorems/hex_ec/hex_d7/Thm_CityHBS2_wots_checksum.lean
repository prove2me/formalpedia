-- Prove2me | Theorems.hex_ec.hex_d7.Thm_CityHBS2_wots_checksum
-- name    : CityHBS2.wots_checksum
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:59.66155+00:00
-- url     : https://prove2.me/theorems/ecd7b5e7-4e0f-5281-961c-6d5f11438899
-- title:
--   Winternitz checksum
-- statement:
--   Let $w \ge 2$, $\ell_2 \ge 1$ and $\ell_1 (w-1) < w^{\ell_2}$. For a message $m = (m_1,\dots,m_{\ell_1}) \in \{0,\dots,w-1\}^{\ell_1}$ let $\mathrm{enc}(m) \in \{0,\dots,w-1\}^{\ell_1+\ell_2}$ be $m$ followed by the $\ell_2$ base-$w$ digits of the checksum $C(m) = \sum_i (w-1-m_i)$. Then
--
--   $$\forall m\ \exists i:\ \mathrm{enc}(m)_i < w-1, \qquad \forall m \ne m'\ \exists i:\ \mathrm{enc}(m')_i < \mathrm{enc}(m)_i.$$
--
--   This is the combinatorial property that makes Winternitz one-time signatures secure: from a signature on $m$ one can only compute chain values at positions $\ge \mathrm{enc}(m)_i$, and any other message needs some position strictly below.
-- source:
--   https://doi.org/10.1007/0-387-34805-0_21

import Definitions.hex_58.hex_65.Def_CityHBS2
import Mathlib

open CityHBS

namespace CityHBS2

theorem wots_checksum (w ℓ₁ ℓ₂ : ℕ) [NeZero w] (hw : 2 ≤ w) (hℓ₂ : 1 ≤ ℓ₂)
    (hcs : ℓ₁ * (w - 1) < w ^ ℓ₂) :
    (∀ m : Fin ℓ₁ → Fin w, ∃ i, (wenc w ℓ₁ ℓ₂ m i : ℕ) < w - 1) ∧
    (∀ m m' : Fin ℓ₁ → Fin w, m ≠ m' → ∃ i, wenc w ℓ₁ ℓ₂ m' i < wenc w ℓ₁ ℓ₂ m i) := by sorry

end CityHBS2
