-- Prove2me | Theorems.hex_e5.hex_dd.Thm_BirkhoffGlobalSection_equivariant_contact_germ_extends_to_diffeomorphism
-- name    : BirkhoffGlobalSection.equivariant_contact_germ_extends_to_diffeomorphism
-- status  : Open
-- author  : @arleee
-- created : 2026-12-07T06:53:19.140552+00:00
-- url     : https://prove2.me/theorems/e5dd2101-b940-5109-86a4-74f845ab670f
-- title:
--   Equivariant contact embedding germs along $S_0$ extend to diffeomorphisms of $S^3$
-- statement:
--   Let $S_0=S^3\cap\{y_3=0\}$ be the standard two-sphere in $S^3\subset\mathbb R^4$ and $\lambda$ the standard contact form. Let $V\supseteq S_0$ be open with $-V=V$, and let $\Psi$ be a map such that, at every $y\in V\cap S^3$, $\Psi$ is smooth, $\Psi(y)\in S^3$, $\Psi(-y)=-\Psi(y)$, and $\Psi$ is a positive contact map,
--   $$\lambda_{\Psi(y)}(D\Psi_y v)=a\,\lambda_y(v)\quad(v\perp y)\ \text{ for some } a>0 .$$
--   Assume $\Psi$ is injective on $S_0$. Then there is an equivariant diffeomorphism $\Phi$ of $S^3$, i.e. a smooth bijection of $S^3$ with smooth inverse and $\Phi(-y)=-\Phi(y)$, which agrees with $\Psi$ on $U\cap S^3$ for some open $U\supseteq S_0$.
--
--   The contact condition makes $\Psi$ a local diffeomorphism of $S^3$ near $S_0$, so $\Psi$ embeds a collar of $S_0$ and $\Psi(S_0)$ is a smoothly embedded antipodally symmetric two-sphere. The statement is the equivariant combination of Alexander's theorem, that every smoothly embedded two-sphere in $S^3$ bounds smooth balls on both sides, with the extension of diffeomorphisms of $S^2$ over the three-ball.
--
--   **Formalization Note** `EquivariantSphereDiffeomorphism` requires ambient smoothness of the map and its inverse only at sphere points; the contact condition is `TopLevel.IsContactAt`.
-- source:
--   J. W. Alexander, On the subdivision of 3-space by a polyhedron, Proc. Nat. Acad. Sci. USA 10 (1924) 6–8 (smooth Schoenflies theorem in dimension three); S. Smale, Diffeomorphisms of the 2-sphere, Proc. Amer. Math. Soc. 10 (1959) 621–626, Theorem A

import Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere
import Definitions.hex_ea.hex_95.Def_BirkhoffGlobalSection_SphereDiffeoIsotopy
open scoped ContDiff

namespace BirkhoffGlobalSection

theorem equivariant_contact_germ_extends_to_diffeomorphism (Ψ : Phase → Phase) (V : Set Phase)
    (hV : IsOpen V) (hS0 : SphereFlow.S0 ⊆ V) (hsymm : ∀ y ∈ V, -y ∈ V)
    (hΨ : ∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ unitThreeSphere ∧
      Ψ (-y) = -Ψ y ∧ TopLevel.IsContactAt Ψ y)
    (hinj : Set.InjOn Ψ SphereFlow.S0) :
    ∃ Φ : EquivariantSphereDiffeomorphism, ∃ U : Set Phase, IsOpen U ∧ SphereFlow.S0 ⊆ U ∧
      ∀ y ∈ U ∩ unitThreeSphere, Φ.toFun y = Ψ y := by
  sorry

end BirkhoffGlobalSection
