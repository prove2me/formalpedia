-- Prove2me | Theorems.hex_db.hex_de.Thm_AutLimits_proposition_7
-- name    : AutLimits.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:28.020409+00:00
-- url     : https://prove2.me/theorems/dbdebe39-adff-5b45-986d-2a394893e8c3
-- title:
--   Proposition 7 (p. 47) — Conversion between Sp and O groups
-- statement:
--   **Proposition 7** (arXiv:2609.19250v1, p. 47). For every odd s ≥ 1, the group O(s,F2) = {M ∈ GL(s,F2) : MᵀM = I_s} is isomorphic to Sp(s−1,F2) (with Sp(0,F2) trivial).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: O(s,F₂), Sp(s−1,F₂) → OGL s, SpGL (s − 1): isometries of the forms with Gram matrices I_s and Ω_{(s−1)/2} in GL; reason: Definition 37, Eqs. (B44), (B46)
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 7, p. 47

import Mathlib
import Definitions.hex_e1.hex_52.Def_AutLimits_FlaggedIsometry

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 7** (conversion between Sp and O groups; arXiv:2609.19250v1, p. 47).
`O(s, F₂) ≅ Sp(s - 1, F₂)` when `s` is odd (`Sp(0, F₂)` trivial). -/
theorem proposition_7 (s : ℕ) (hs : Odd s) : Nonempty (OGL s ≃* SpGL (s - 1)) := by sorry

end AutLimits
