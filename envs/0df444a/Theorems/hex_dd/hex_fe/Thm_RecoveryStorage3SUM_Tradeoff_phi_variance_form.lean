-- Prove2me | Theorems.hex_dd.hex_fe.Thm_RecoveryStorage3SUM_Tradeoff_phi_variance_form
-- name    : RecoveryStorage3SUM.Tradeoff.phi_variance_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:07:39.448927+00:00
-- url     : https://prove2.me/theorems/ddfe4ebf-756c-5d9c-91ab-6af6933747c4
-- title:
--   Section 5.3: $U_0\Phi(c)=(U_0c-U_1)^2+(U_0U_2-U_1^2)$, $U_1^2\le U_0U_2$
-- statement:
--   The check value $\Phi(c)$ of Section 5.3 (p.15) in variance form.
--
--   Let $S$ be a finite set of integer pairs (in the paper, the class of a residue $r$), and let
--   $$U_e=\sum_{(a,b)\in S}(a+b)^e\quad(e=0,1,2),\qquad \Phi(c)=\sum_{(a,b)\in S}(a+b-c)^2 ,$$
--   so that $U_0=|S|$. Then
--
--   $$U_0\,\Phi(c)=\bigl(U_0c-U_1\bigr)^2+\bigl(U_0U_2-U_1^2\bigr)\qquad\text{and}\qquad U_1^2\le U_0U_2 .$$
--
--   The paper computes $\Phi(c)=U_2(r)-2cU_1(r)+c^2U_0(r)$ from three target-independent arrays. This identity completes the square. As a function of the target $c$, $\Phi(c)$ is a parabola centred at the mean sum $U_1/U_0$ of the class. Its minimum value $(U_0U_2-U_1^2)/U_0$ is $|S|$ times the variance of the sums in the class, which is nonnegative by Cauchy–Schwarz. In particular, $\Phi(c)\ge(U_0U_2-U_1^2)/U_0$ for every target of the class whenever the class is nonempty.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3 ('Computing the check': Phi(c) = U_2(r) - 2c U_1(r) + c^2 U_0(r)), p.15; completed-square (variance) form

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Variance form of the check value of Section 5.3, p.15: for a finite set `S` of pairs (the class
of `r`) with power sums `U_e = ∑_{(a,b) ∈ S} (a + b)^e`,
`U₀ · Φ(c) = (U₀ c - U₁)² + (U₀ U₂ - U₁²)` where `Φ(c) = ∑_S (a + b - c)²`, and `U₁² ≤ U₀ U₂`.
So among all targets of the class, `Φ(c)` is smallest near the mean sum `U₁/U₀`, and
`U₀ Φ(c) ≥ U₀ U₂ - U₁² ≥ 0`. -/
theorem phi_variance_form (S : Finset (ℤ × ℤ)) (c : ℤ) :
    (S.card : ℤ) * ∑ x ∈ S, (x.1 + x.2 - c) ^ 2 =
        ((S.card : ℤ) * c - ∑ x ∈ S, (x.1 + x.2)) ^ 2 +
          ((S.card : ℤ) * ∑ x ∈ S, (x.1 + x.2) ^ 2 - (∑ x ∈ S, (x.1 + x.2)) ^ 2) ∧
      (∑ x ∈ S, (x.1 + x.2)) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (x.1 + x.2) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
