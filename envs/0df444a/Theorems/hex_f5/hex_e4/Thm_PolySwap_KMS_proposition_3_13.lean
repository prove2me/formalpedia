-- Prove2me | Theorems.hex_f5.hex_e4.Thm_PolySwap_KMS_proposition_3_13
-- name    : PolySwap.KMS.proposition_3_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-11T02:42:27.29403+00:00
-- url     : https://prove2.me/theorems/f5e4608a-8233-4545-887b-26d932a9e41e
-- title:
--   Proposition 3.13 — every vertex link of a nice $F^{\mathcal I}X$ has $h^1\ge\beta_2$ and $H^1=1$
-- statement:
--   Let $r,d\in\mathbb N$, $d\ge3$, and $T\in\mathbb N$, $T\ge4$. There exist $\beta_2>0$ and $q_0\in\mathbb N$ such that for all prime powers $q=p^m\ge q_0$, all groups $\Lambda$ without non-trivial elements of order $p$, all irreducible polynomials $f\in\mathbb F_q[t]$ of degree $\ge2$ and all nice sets of $T$ disjoint colours $\mathcal I\in\binom{[d]}{r+1}^{[T]}$, every vertex $v\in F^{\mathcal I}X(0)$ satisfies
--   $$h^1\big(F^{\mathcal I}X_v,\Lambda\big)\ge\beta_2\quad\text{and}\quad H^1\big(F^{\mathcal I}X_v,\Lambda\big)=1,$$
--   where $X=X(A_d,\mathbb F_q,f)$.
--
--   Differences from the source:
--   - encoding: r ∈ ℕ (the paper's ℕ excludes 0: it writes ℕ₀ for {0, 1, …}, p. 9; Definitions 2.11 and 2.14 assume 1 ≤ r) → hypothesis 1 ≤ r; reason: the paper's standing convention made explicit
--   - encoding: a prime power q = p^m and the field F_q → a finite field F (Fintype F) with q = Fintype.card F and p = ringChar F; reason: every finite field has prime-power order q and prime characteristic p; same instances
--   - encoding: groups Λ without non-trivial elements of order p → any group Λ (Type*) with ∀ g, g ^ ringChar F = 1 → g = 1; reason: p is prime, so g ≠ 1 with g^p = 1 has order exactly p; same groups
--   - encoding: X(A_d, F_q, f) = CC(SL_{d+1}(F_q[t]/(f)); (π_f(U_{[d]∖{i}}))_{i∈[d]}) with the uniform top-level distribution → kmsX d F f: cosetComplex over SL (Fin (d+1)) (AdjoinRoot f) of Hf d F f i = (U d F ([d]∖{i})).map (SpecialLinearGroup.map (AdjoinRoot.mk f)), vertices ⟨i, gH^f_i⟩ : Σ i, G ⧸ H^f_i, colour i; reason: Lean convention (0-based matrix indices, F_q[t]/(f) as AdjoinRoot f); the same complex and weights
--   - encoding: h¹(Y, Λ) ≥ β with h¹ the minimum ratio ‖d₁ϕ‖ / min_{ψ∈Z¹} dist(ϕ, ψ) over ϕ ∉ Z¹ (Definition 2.8) → HOneGe: every 1-cochain ϕ has a 1-cocycle ψ with β · dist(ϕ, ψ) ≤ ‖d₁ϕ‖; reason: equivalent on a finite complex with positive Garland weights: the minimum distance to Z¹ is attained and positive for ϕ ∉ Z¹, and ϕ ∈ Z¹ takes ψ = ϕ
--   - encoding: H¹(Y, Λ) = 1 (every orbit of a cocycle is that of the trivial cocycle, equivalently B¹ = Z¹) → H1Trivial: every 1-cocycle equals d₀g on every ordered edge for some 0-cochain g; reason: the paper's equivalence (p. 12); cochains are total functions and only their values on the complex count
--   - reading: condition (e) of Definition 3.6: 'for every pair of J-bins B, B′' → IsNice quantifies (e) over every pair (ℓ, ℓ′) of nonempty bins, B = B′ included; empty bins are omitted, as the definition says; reason: a pair is an arbitrary pair, as the proof of Lemma 3.7 counts it (p. 34: 'This count allows the two bins to belong to arbitrary color sets, as in the definition'); reading it as two different bins would weaken Lemma 3.7
--   - encoding: β₂ > 0 and q₀ depending on (r, d, T), for all fields, groups and polynomials → ∃ β₂ > 0, ∃ q₀ : ℕ after r, d, T and before F : Type u, Λ : Type v; reason: quantifier order as printed; Lean fixes one universe for F and one for Λ
-- source:
--   Dikstein, Oppenheim, Valentiner-Branth, Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs, STOC 2027 submission (manuscript sha256 b9cb2095…), Proposition 3.13, p. 26

import Mathlib
import Definitions.hex_d7.hex_91.Def_PolySwap_KMS_Complex
import Definitions.hex_b1.hex_48.Def_PolySwap_KMS_Cohomology
import Definitions.hex_ed.hex_89.Def_PolySwap_KMS_Dehn
import Definitions.hex_0d.hex_a3.Def_PolySwap_KMS_KMSComplex

open Polynomial

universe u v

namespace PolySwap.KMS

/-- **Proposition 3.13**, p. 26. Let `r, d ∈ ℕ`, `d ≥ 3`, `T ≥ 4`. There exist `β₂ > 0` and
`q₀ ∈ ℕ` such that for all prime powers `q = p^m ≥ q₀`, all groups `Λ` without non-trivial
elements of order `p`, all irreducible `f ∈ F_q[t]` of degree `≥ 2` and all nice sets `I` of `T`
disjoint colour sets, every vertex `v` of `F^I X`, `X = X(A_d, F_q, f)`, has
`h¹((F^I X)_v, Λ) ≥ β₂` and `H¹((F^I X)_v, Λ) = 1`. -/
theorem proposition_3_13 (r d T : ℕ) (hr : 1 ≤ r) (hd : 3 ≤ d) (hT : 4 ≤ T) :
    ∃ β₂ : ℝ, 0 < β₂ ∧ ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
      ∀ (Λ : Type v) [Group Λ], (∀ g : Λ, g ^ ringChar F = 1 → g = 1) →
      ∀ f : F[X], Irreducible f → 2 ≤ f.natDegree →
      ∀ I ∈ disjointColorSets d r T, IsNice d I →
      ∀ v ∈ (kmsFI d F f I).vertices,
        ((kmsFI d F f I).link {v}).HOneGe Λ β₂ ∧ ((kmsFI d F f I).link {v}).H1Trivial Λ := by sorry

end PolySwap.KMS
