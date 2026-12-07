-- Prove2me | Theorems.hex_e7.hex_be.Thm_BirkhoffGlobalSection_contactomorphism_rel_equator
-- name    : BirkhoffGlobalSection.contactomorphism_rel_equator
-- status  : Open
-- author  : @arleee
-- created : 2026-12-07T06:53:04.016288+00:00
-- url     : https://prove2.me/theorems/e7bec58b-4212-5ed1-a3a1-a1ac4cca65c0
-- title:
--   A diffeomorphism of $S^3$ that is contact near $S_0$ agrees near $S_0$ with a contactomorphism
-- statement:
--   Let $(S^3,\xi_0)$ be the standard contact sphere, $\xi_0=\ker\lambda$, and $S_0=S^3\cap\{y_3=0\}$. Let $\Phi$ be an equivariant diffeomorphism of $S^3$ (smooth with smooth inverse, $\Phi(-y)=-\Phi(y)$) which is a positive contact map near $S_0$: for some open $U\supseteq S_0$ and every $y\in U\cap S^3$,
--   $$\lambda_{\Phi(y)}(D\Phi_y v)=a\,\lambda_y(v)\quad(v\perp y)\ \text{ for some } a>0 .$$
--   Then there is a coorientation-preserving contactomorphism $\Psi$ of $(S^3,\xi_0)$, with smooth inverse, which agrees with $\Phi$ on $U'\cap S^3$ for some open $U'\supseteq S_0$.
--
--   The contact structure $\Phi^*\xi_0$ is tight and coincides with $\xi_0$ near $S_0$, which splits $S^3$ into two balls. The statement is Eliashberg's theorem that tight contact structures on the three-ball agreeing near the boundary are isotopic relative to the boundary, combined with Gray stability.
--
--   **Formalization Note** `Ψ` is a `TopLevel.SphereContacto`; it is not required to commute with $y\mapsto -y$. Ambient smoothness is required only at sphere points.
-- source:
--   Y. Eliashberg, Contact 3-manifolds twenty years since J. Martinet’s work, Ann. Inst. Fourier 42 (1992) 165–192, Theorem 2.1.3; J. W. Gray, Some global properties of contact structures, Ann. of Math. 69 (1959) 421–450

import Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere
import Definitions.hex_ea.hex_95.Def_BirkhoffGlobalSection_SphereDiffeoIsotopy
open scoped ContDiff

namespace BirkhoffGlobalSection

theorem contactomorphism_rel_equator (Φ : EquivariantSphereDiffeomorphism) (U : Set Phase)
    (hU : IsOpen U) (hS0 : SphereFlow.S0 ⊆ U)
    (hc : ∀ y ∈ U ∩ unitThreeSphere, TopLevel.IsContactAt Φ.toFun y) :
    ∃ Ψ : TopLevel.SphereContacto, ∃ U' : Set Phase, IsOpen U' ∧ SphereFlow.S0 ⊆ U' ∧
      ∀ y ∈ U' ∩ unitThreeSphere, Ψ.toFun y = Φ.toFun y := by
  sorry

end BirkhoffGlobalSection
