-- Prove2me | Theorems.hex_df.hex_86.Thm_WeilConjectures_Etale_chartConfig_vHyps
-- name    : WeilConjectures.Etale.chartConfig_vHyps
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:25.391689+00:00
-- url     : https://prove2.me/theorems/df86e3be-498a-5473-8bfc-ee979b32fbc6
-- title:
--   The auxiliary hypotheses of a chart hold after base change
-- statement:
--   Let $K$ be a field with $\ell\neq 0$ in $K$, $\varphi:A\to C$ a map of finitely generated $K$-algebras over $K$, $p_\Gamma:P\to\mathbb P^1_A$ with $\pi_Ap_\Gamma$ locally projective over $K$, and a chart over $C$ ($i'$, $t'$, finite $r'$, finite $p_\Gamma'$, $i'\circ r'$ locally quasi-finite) whose compactification $P'\to\operatorname{Spec}C$ is the base change of $P\to\operatorname{Spec}A$ and with $t'$ the base change of $\mathbb A^1_C\subset\mathbb P^1_C$ along $p_\Gamma'$. Then the auxiliary hypotheses of the chart over $C$ hold: local finite type over $K$, noetherianity of $C$ and $C[T]$, local projectivity of $r'$, $\pi_Cp_\Gamma'$ and $\pi_C$, the factorizations through $\mathbb A^1_C$, the fibre dimension bounds ($\le 1$ for $\mathbb A^1_C$, $\le 0$ for $i'\circ r'$), and invertibility of $\ell$ on $\mathbb A^1_C$ and $\operatorname{Spec}C$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 45.6 (tag 01WL), p. 107. Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 16.8 (tag 01TB), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

theorem WeilConjectures.Etale.chartConfig_vHyps (ℓ : ℕ) {K : Type} [Field K] (hℓ : (ℓ : K) ≠ 0)
    {A C : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (φ : A →+* C) (hφ : φ.comp (algebraMap K A) = algebraMap K C)
    {P : Scheme.{0}} (pΓ : P ⟶ P1 A) (hc : LocallyProjective K (pΓ ≫ P1.π A))
    {X' M' P' : Scheme.{0}} (i' : X' ⟶ M') (t' : M' ⟶ P') (r' : M' ⟶ 𝔸¹[C]) [IsFinite r'] (pΓ' : P' ⟶ P1 C)
    [IsFinite pΓ'] [LocallyQuasiFinite (i' ≫ r')] {vP : P' ⟶ P}
    (hPf : IsPullback vP (pΓ' ≫ P1.π C) (pΓ ≫ P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hA' : IsPullback t' r' pΓ' (P1.ιU C)) :
    LocallyOfFiniteType ((pΓ' ≫ P1.π C) ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))) ∧
    LocallyOfFiniteType (P1.π C ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))) ∧
    IsLocallyNoetherian (Spec (.of C)) ∧ IsLocallyNoetherian (𝔸¹[C]) ∧
    LocallyProjective K r' ∧ LocallyProjective K (pΓ' ≫ P1.π C) ∧ LocallyProjective K (P1.π C) ∧
    (i' ≫ t') ≫ (pΓ' ≫ P1.π C) = ((i' ≫ r') ≫ P1.ιU C) ≫ P1.π C ∧
    (∀ s' : Spec (.of C), topologicalKrullDim ↥((P1.ιU C ≫ P1.π C).base ⁻¹' {s'}) ≤ 1) ∧
    (∀ y : 𝔸¹[C], topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ 0) ∧
    IsUnit (ℓ : Γ(𝔸¹[C], ⊤)) ∧ IsUnit (ℓ : Γ(Spec (.of C), ⊤)) ∧
    (i' ≫ t') ≫ pΓ' = (i' ≫ r') ≫ P1.ιU C ∧
    (i' ≫ t') ≫ (pΓ' ≫ P1.π C) =
      (i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : C →+* Polynomial C)) := by sorry
