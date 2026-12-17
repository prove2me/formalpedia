-- Prove2me | Theorems.hex_fb.hex_82.Thm_PantheonSep_equation_1
-- name    : PantheonSep.equation_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:08.906977+00:00
-- url     : https://prove2.me/theorems/fb8280e5-bc12-5253-aef0-045999ed0053
-- title:
--   Equation (1) (Section 4): $U^*=\det(U)^{-1}V^\dagger U^{\otimes(d-1)}V$ for every unitary $U$ on $\mathbb C^d$
-- statement:
--   For every $d\ge1$ and every unitary $U$ on $\mathbb C^d$, the complex conjugate of $U$ in the standard basis is exactly
--   $$U^*=\frac1{\det U}\,V^\dagger U^{\otimes(d-1)}V,$$
--   with $V=\sum_x|\bar x\rangle\langle x|$ the antisymmetric isometry of Section 4.
--
--   Differences from the source:
--   - encoding: d ≥ 2 implicit (d − 1 queries), [d] = {1, …, d} → d = m + 1 for every m ≥ 0 (so d = 1 is included), [d] = Fin (m+1) 0-based with the paper's d as Fin.last m; reason: at d = 1 both sides equal conj(u) = u⁻¹; a re-indexing
-- source:
--   Aaronson, Bouland, Docter, Nehoran, arXiv:2609.38704v1, Equation (1) (Section 4), p. 13

import Mathlib
import Definitions.hex_bb.hex_13.Def_PantheonSep_ConjIsometry

set_option autoImplicit false

open scoped Matrix

namespace PantheonSep

/-- **Equation (1) (Section 4)**, arXiv:2609.38704v1, p. 13. For every `d ≥ 1` (here `d = m + 1`)
and every unitary `U` on `ℂ^d`, the complex conjugate of `U` in the standard basis is exactly
`U* = det(U)⁻¹ · V† U^{⊗(d−1)} V`, with `V = ∑_x |x̄⟩⟨x|` the antisymmetric isometry. -/
theorem equation_1 (m : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ) :
    U.map star = (U.det)⁻¹ • ((antisymIso m)ᴴ * tensorPowMat m U * antisymIso m) := by sorry

end PantheonSep
