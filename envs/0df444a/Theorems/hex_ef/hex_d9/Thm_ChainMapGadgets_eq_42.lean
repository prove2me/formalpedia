-- Prove2me | Theorems.hex_ef.hex_d9.Thm_ChainMapGadgets_eq_42
-- name    : ChainMapGadgets.eq_42
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:29:30.275538+00:00
-- url     : https://prove2.me/theorems/efd9fff7-98d8-5dfb-858d-8a0a1431e25e
-- title:
--   Section 5.1, Eq. (42) — the logical action $\Gamma$ is linear and every logically targeted family is empty or affine
-- statement:
--   Let $A$, $B$ be CSS codes with logical bases as in Proposition 4.1 (rows of $L_Z^Q$ a basis of $H_1(Q)$, rows of $L_X^Q$ a basis of $H^1(Q)$). Then (a) the logical action map $\Gamma(\gamma_1)=(\Gamma_Z(\gamma_1),\Gamma_X(\gamma_1))$ (40) is linear on $\mathrm{Hom}_1(B,A)$: $\Gamma(\gamma+\gamma')=\Gamma(\gamma)+\Gamma(\gamma')$ and $\Gamma(c\gamma)=c\,\Gamma(\gamma)$ for $\gamma,\gamma'\in\mathrm{Hom}_1(B,A)$, $c\in\mathbb F_2$; (b) for every linear $\mathcal T:\mathbb F_2^{k_A\times k_B}\oplus\mathbb F_2^{k_B\times k_A}\to\mathbb F_2^t$ and $b\in\mathbb F_2^t$, the logically targeted family $\mathrm{Hom}_1(B,A)|_{(\mathcal T,b)}=\{\gamma_1\in\mathrm{Hom}_1(B,A)\mid\mathcal T(\Gamma(\gamma_1))=b\}$ (42) is either empty or an affine subspace of $\mathrm{Hom}_1(B,A)$: for each of its elements $\gamma_1^{(0)}$ it equals $\gamma_1^{(0)}+\{\delta\in\mathrm{Hom}_1(B,A)\mid\mathcal T(\Gamma(\delta))=0\}=\gamma_1^{(0)}+\ker(\mathcal T\circ\Gamma)$.
--
--   Differences from the source:
--   - reading: logical representatives "fixed" (p. 10), with rows of $L_X$ "representatives of X-type logical operators" → rows of $L_Z^Q$, $L_X^Q$ represent bases of $H_1(Q)$, $H^1(Q)$; reason: needed for $\Gamma_Z$, $\Gamma_X$ of (32)-(33) to be unique (as for Proposition 4.1)
--   - encoding: "affine subspace of $\mathrm{Hom}_1(B,A)$" → the set equals $\gamma_1^{(0)}+\ker(\mathcal T\circ\Gamma|_{\mathrm{Hom}_1})$ for each of its elements $\gamma_1^{(0)}$; reason: a nonempty coset of the subspace $\ker(\mathcal T\circ\Gamma)$ is exactly an affine subspace with that direction (cf. Eq. (23))
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Section 5.1, Eq. (42) (logically targeted family is affine), p. 10

import Mathlib
import Definitions.hex_96.hex_de.Def_ChainMapGadgets_LogicalAction

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Section 5.1, Eq. (42)** (arXiv:2607.02482v1, Section 5.1, Eqs. (40)-(42), p. 10).
After fixing logical representatives for codes A and B, `Γ_Z(γ₁)` and `Γ_X(γ₁)` (Eqs. (32),
(33)) depend linearly on `γ₁ ∈ Hom₁(B, A)`, so the logical action map
`Γ(γ₁) := (Γ_Z(γ₁), Γ_X(γ₁))` (40) is linear on `Hom₁(B, A)`. For every linear
`𝒯 : 𝔽₂^{k_A × k_B} ⊕ 𝔽₂^{k_B × k_A} → 𝔽₂^t` (41) and `b ∈ 𝔽₂^t`, the logically targeted family
`Hom₁(B, A)|_(𝒯, b) := {γ₁ ∈ Hom₁(B, A) | 𝒯(Γ_Z(γ₁), Γ_X(γ₁)) = b}` (42) is either empty or an
affine subspace of `Hom₁(B, A)`: for each of its elements `γ₁⁽⁰⁾` it equals
`γ₁⁽⁰⁾ + ker(𝒯 ∘ Γ)`, with `ker(𝒯 ∘ Γ) = {δ ∈ Hom₁(B, A) | 𝒯(Γ(δ)) = 0}`.

Logical bases as in Proposition 4.1: the rows of `L_Z^Q` represent a basis of `H₁(Q)`, the rows
of `L_X^Q` a basis of `H¹(Q)`. -/
theorem eq_42 (A B : CSSCode) {kA kB : ℕ}
    (LZA LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLZA : IsZLogicalBasis A LZA) (hLXA : IsXLogicalBasis A LXA)
    (hLZB : IsZLogicalBasis B LZB) (hLXB : IsXLogicalBasis B LXB) :
    (∀ γ ∈ Hom1 B A, ∀ γ' ∈ Hom1 B A,
        logicalAction B A LZA LXA LZB LXB (γ + γ') =
          logicalAction B A LZA LXA LZB LXB γ + logicalAction B A LZA LXA LZB LXB γ') ∧
      (∀ (c : ZMod 2), ∀ γ ∈ Hom1 B A,
        logicalAction B A LZA LXA LZB LXB (c • γ) = c • logicalAction B A LZA LXA LZB LXB γ) ∧
      ∀ {t : ℕ}
        (T : (Matrix (Fin kA) (Fin kB) (ZMod 2) × Matrix (Fin kB) (Fin kA) (ZMod 2)) →ₗ[ZMod 2]
          (Fin t → ZMod 2))
        (b : Fin t → ZMod 2),
        targetedFamily B A LZA LXA LZB LXB T b = ∅ ∨
          ∀ γ0 ∈ targetedFamily B A LZA LXA LZB LXB T b,
            targetedFamily B A LZA LXA LZB LXB T b =
              (fun δ => γ0 + δ) ''
                {δ | δ ∈ Hom1 B A ∧ T (logicalAction B A LZA LXA LZB LXB δ) = 0} := by sorry

end ChainMapGadgets
