-- Prove2me | Theorems.hex_ef.hex_dd.Thm_CatalyticQEC_ea_singleton_bound
-- name    : CatalyticQEC.ea_singleton_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:53.010383+00:00
-- url     : https://prove2.me/theorems/efdd56a0-1d48-5cb2-8a79-37bd8e3a0053
-- title:
--   EA quantum Singleton bound (Sec. 6, p. 24), for k ≥ 1 — n − k + c ≥ 2(d − 1)
-- statement:
--   For every $[[n,k,d;c]]$ code with $k\ge1$, i.e. every $C\le(\mathbb Z_2)^{2n}$ with $\dim C=n+k-c$, $c=\tfrac12\dim\mathrm{symp}(C^\perp)$ and distance at least $d$ (every nonzero $u$ of weight $<d$ has $u\notin C$ or $u\in\mathrm{iso}(C^\perp)$): $n-k+c\ge2(d-1)$.
--
--   Differences from the source:
--   - encoding: "The new quantum Singleton bound is n − k + c ≥ 2(d − 1)" for every [[n, k, d; c]] code → hypothesis k ≥ 1; reason: the distance of Sec. 2.4 is the maximal d with the stated property, and it exists only for k ≥ 1; for k = 0 every nonzero u ∈ C lies in iso(C^⊥), so no maximal d exists and there is no [[n, 0, d; c]] code in the sense of Sec. 2.4; k ≥ 1 only excludes these undefined cases (without it the HasDistance form would fail at n = 1, C = 0, d = 3)
--   - generalization: distance d → HasDistance C d (distance at least d); reason: covers codes of exact distance d
--   - encoding: n − k + c ≥ 2(d − 1) → inequality in ℤ; reason: no truncated subtraction
-- source:
--   arXiv:quant-ph/0608027v2, EA quantum Singleton bound (Sec. 6, p. 24), p. 24

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 6, EA quantum Singleton bound (p. 24).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **EA quantum Singleton bound** (Sec. 6, p. 24), with `k ≥ 1`. Every `[[n, k, d; c]]` code with `k ≥ 1`
satisfies `n - k + c ≥ 2(d - 1)`. -/
theorem ea_singleton_bound {n k c d : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n)))
    (hC : IsCodeParams n k c C) (hk : 1 ≤ k) (hd : HasDistance C d) :
    2 * ((d : ℤ) - 1) ≤ (n : ℤ) - k + c := by sorry

end CatalyticQEC
