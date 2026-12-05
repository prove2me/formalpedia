-- Prove2me | Theorems.hex_dd.hex_83.Thm_WeilConjectures_P1Proper_StrictDescent_exists_residue_refine
-- name    : WeilConjectures.P1Proper.StrictDescent.exists_residue_refine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:35.915588+00:00
-- url     : https://prove2.me/theorems/dd839cad-dca3-5cf3-8858-46deebbd6c76
-- title:
--   Refinement of residue fields between henselized neighbourhoods
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. `APClass A'` says that $A'$ is a noetherian local ring with the order-one approximation property along its maximal ideal (Lean `AP₁Ideal`). Assume `APClass` holds for every $B^h$. For a neighbourhood $N$, a finitely generated $\kappa(B^h)$-algebra $C$ and $\tau:C\to\kappa(O^{sh})$ over $B^h\to O^{sh}$, there is a factorization $B^h\to A_2\to O^{sh}$ by local maps with `APClass A₂` such that $\tau$ factors through $\kappa(A_2)$ compatibly.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, general case, p. 20. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0A04), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_93.hex_e1.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy1
import Mathlib

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.StrictDescent
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent WeilConjectures.P1Proper
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

theorem WeilConjectures.P1Proper.StrictDescent.exists_residue_refine (hAP : ∀ N : WeilConjectures.P1Proper.StrictDescent.ANbhd s, APClass N.Bh) (N : WeilConjectures.P1Proper.StrictDescent.ANbhd s)
    (C : Type) [CommRing C] [Algebra (ResidueField N.Bh) C]
    [Algebra.FiniteType (ResidueField N.Bh) C] (τ : C →+* ResidueField (OSh s))
    (hτ : τ.comp (algebraMap (ResidueField N.Bh) C) = ResidueField.map N.toOShh.toRingHom) :
    ∃ (A₂ : Type) (_ : CommRing A₂) (_ : IsLocalRing A₂) (_ : APClass A₂) (ψ : N.Bh →+* A₂)
      (_ : IsLocalHom ψ) (φ₂ : A₂ →+* OSh s) (_ : IsLocalHom φ₂),
      φ₂.comp ψ = N.toOShh.toRingHom ∧
      ∃ σ : C →+* ResidueField A₂, σ.comp (algebraMap (ResidueField N.Bh) C) =
        ResidueField.map ψ ∧ (ResidueField.map φ₂).comp σ = τ := by sorry
