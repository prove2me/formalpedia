-- Prove2me | Theorems.hex_db.hex_c9.Thm_WeilConjectures_Etale_tHenselization_sections_restrict_bijective
-- name    : WeilConjectures.Etale.tHenselization_sections_restrict_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:35.390971+00:00
-- url     : https://prove2.me/theorems/dbc99a2b-c296-5f83-aba4-e8998f87bddc
-- title:
--   Hartogs for $A\{t\}$: $H^0(U,\mathcal O)=A\{t\}$
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian integrally closed local domain, $V$ open with complement of codimension $\ge2$ and $U$ its preimage in $\operatorname{Spec}A\{t\}$. Then $\Gamma(\operatorname{Spec}A\{t\},\mathcal O)\to\Gamma(U,\mathcal O)$ and $A\{t\}\to\Gamma(U,\mathcal O)$ are bijective.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 b) ($H^0(U,\mathcal O)=A\{t\}$, $H^0(V,\mathcal O)=A$, $H^0(U_\nu,\mathcal O)=A\{t\}/t^{\nu+1}A\{t\}$, a free $A$-module), p. 79 (PDF p. 95). Stacks Project, chapter Properties of Schemes (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0345), p. 16. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 157.4 (tag 031S), Serre's criterion, p. 429. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

set_option autoImplicit false
open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tHenselization_sections_restrict_bijective
    (A : Type) [ringA : CommRing A] [localA : IsLocalRing A] [noetherianA : IsNoetherianRing A]
    [domainA : IsDomain A] [normalA : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    let B := THens A (IsLocalRing.maximalIdeal A)
    let q : Spec (.of B) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (tBase A (IsLocalRing.maximalIdeal A)))
    Function.Bijective ((Spec (.of B)).presheaf.map
        (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op) ∧
      Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (.of B)).presheaf.map (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op) := by sorry
