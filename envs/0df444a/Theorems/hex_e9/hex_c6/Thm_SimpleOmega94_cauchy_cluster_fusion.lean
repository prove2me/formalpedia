-- Prove2me | Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
-- name    : SimpleOmega94.cauchy_cluster_fusion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:58:07.573338+00:00
-- url     : https://prove2.me/theorems/e9c658e3-73fb-5400-a236-76d4cf4300bc
-- title:
--   Cauchy-pairing cluster fusion and two-point surjectivity over Z (Lemma 5.1)
-- statement:
--   Let $\Lambda = \bigoplus_{h \in \frac{1}{2}\mathbb{Z}_{\ge 0}} V_h$ be the exterior algebra over $\mathbb{Z}$ on generators $\psi_0, \psi_1, \dots$ of half-integer degree $\deg \psi_m = m + \frac{1}{2}$, where $V_{m/2}$ has basis indexed by strict partitions $I \subset \mathbb{N}$ with $\sum_{i \in I} (2i + 1) = m$. For distinct $z_1, \dots, z_k$ in a field $K$ and doubled energies $h : \{1, \dots, k\} \to \mathbb{N}$, the *Cauchy-pairing tensor* $C(h/2; z)$ pairs distinct-site generators via
--   \[
--     \kappa_{z, w}(\psi_m, \psi_n) \;=\; (-1)^m \binom{m + n}{m} (z - w)^{-(m + n + 1)}
--   \]
--   and evaluates basis wedges by the Pfaffian of the resulting distinct-site skew matrix.
--
--   Show that there exists an integer two-point fusion map $\mathrm{twoPtFusion}$ (at offsets $(0, 1)$) with the following two properties (Lemma 5.1):
--
--   1. **Cluster fusion over every field $K$:** For every partition $\mathrm{blk} : \{1, \dots, k\} \to \{1, \dots, s\}$, offsets $\alpha_1, \dots, \alpha_k \in K$ distinct within each cluster, and doubled energies $h_1, \dots, h_k \in \mathbb{N}$, there exist a cluster-grouping sign $\varepsilon_{\mathrm{perm}} \in \{\pm 1\}$ (equal to $1$ when $\mathrm{blk}$ is monotone) and cluster-local linear maps $I_j(e_j) : \bigotimes_{i \in J_j} V_{h_i/2} \to V_{e_j/2}$ independent of $p$ and $w$ (equal to the identity on singleton clusters at offset $0$ and to $\mathrm{twoPtFusion}$ cast into $K$ on two-point clusters at offsets $(0, 1)$) such that for every injective $p : \{1, \dots, s\} \to K$, putting $z_i(w) = p_{\mathrm{blk}(i)} + w \alpha_i$ and
--   \[
--     Q(w) \;=\; \prod_{\substack{i < i' \\ \mathrm{blk}(i) \neq \mathrm{blk}(i')}} \bigl((p_{\mathrm{blk}(i)} - p_{\mathrm{blk}(i')}) + (\alpha_i - \alpha_{i'}) w\bigr)^{\lfloor (\sum h_i)/2 \rfloor},
--   \]
--   we have $Q(0) \neq 0$, $Q(w) \neq 0$ whenever $z(w)$ is injective, and cleared numerators $P_I(w) \in K[w]$ satisfy $P_I / Q = w^{\lfloor (\sum h_i)/2 \rfloor} \operatorname{Pf}(C(h/2; z(w)))$ both in $K(w)$ and pointwise at every collision-free $w \in K$, while in $K[[w]]$
--   \[
--     P_I(w) \;=\; Q(w) \sum_{n \ge 0} w^n \cdot \varepsilon_{\mathrm{perm}} \sum_{\sum e_j = 2n} \bigl\langle C(e/2; p),\, \bigotimes_{j=1}^s I_j(e_j)(I|_{J_j}) \bigr\rangle.
--   \]
--   2. **Two-point surjectivity over $\mathbb{Z}$:** For all doubled energies $e, g \in \mathbb{N}$, setting $M := e + g + \lfloor\sqrt{4eg}\rfloor + \lfloor\sqrt{e}\rfloor + \lfloor\sqrt{g}\rfloor$ (which satisfies $M/2 \le (\sqrt{e/2} + \sqrt{g/2})^2 + \sqrt{e/2} + \sqrt{g/2}$), the map
--   \[
--     \bigoplus_{h = 0}^{M} V_{h/2} \longrightarrow \operatorname{Hom}_{\mathbb{Z}}(V_{g/2}, V_{e/2}), \qquad (v_h)_h \longmapsto \sum_{h=0}^{M} \mathrm{twoPtFusion}_{e, g, h}(v_h, \cdot),
--   \]
--   is surjective over $\mathbb{Z}$ (every matrix unit $E_{A, B}$ lies in its integer image).

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Lemma 5.1 (Cluster fusion and two-point surjectivity):**
There exists a `ℤ`-valued two-point fusion map `twoPtFusion` (at offsets `(0, 1)`) such that:
1. **(Cluster fusion over any field `K`):** For any partition `blk : Fin k → Fin s`, offsets
   `α : Fin k → K` distinct on each cluster, and doubled energies `h : Fin k → ℕ`, there exist a
   permutation sign `ε_perm ∈ {±1}` (`1` when `Monotone blk`) and cluster-local fusion maps
   `I_fusion j e` (independent of `p` and `w`, acting as the identity on singleton clusters at
   offset `0` and agreeing with `Int.cast ∘ twoPtFusion` on two-point clusters at offsets `(0, 1)`)
   such that for every injective `p : Fin s → K`, with the explicit inter-cluster denominator
   `Q(w) = ∏_{i < i', blk i ≠ blk i'} ((p (blk i) - p (blk i')) + (α i - α i') w)^{⌊(∑ h)/2⌋}`
   and cleared numerators `P I : Polynomial K`:
   - `Q.eval 0 ≠ 0` and `Q.eval w ≠ 0` whenever `i ↦ p (blk i) + w * α i` is injective;
   - `P I / Q = X^{⌊(∑ h)/2⌋} · Pf(C(h; p ∘ blk + X · α))` in `RatFunc K` (all characteristics,
     including finite fields) and at every collision-free `w : K`;
   - `(P I : PowerSeries K) = (Q : PowerSeries K) * S_I`, where the `n`-th coefficient of `S_I`
     is `ε_perm · ∑_{∑ e_j = 2n} ∑_E Pf(C(e; p))_E · ∏_j I_fusion j (e_j) (I|_{J_j}) (E_j)`.
2. **(Two-point surjectivity over `ℤ`):** For all doubled energies `e g : ℕ` and basis elements
   `A : StrictPart e`, `B : StrictPart g`, putting
   `M := e + g + Nat.sqrt (4 * e * g) + Nat.sqrt e + Nat.sqrt g`
   (which obeys `M / 2 ≤ (√(e/2) + √(g/2))² + √(e/2) + √(g/2)`), there exist integer coefficients
   `c` on `⨁_{h ≤ M} V_{h/2}` whose image under `twoPtFusion e g` is the exact matrix unit
   `E_{A, B}` (`1` at `(A', B') = (A, B)`, `0` otherwise). -/
theorem cauchy_cluster_fusion :
    ∃ twoPtFusion : ∀ (e g h : ℕ), StrictPart h → StrictPart g → StrictPart e → ℤ,
      -- (1) Cluster fusion over every field `K`
      (∀ (K : Type) [Field K] {k s : ℕ} (blk : Fin k → Fin s) (α : Fin k → K)
          (_hα : ∀ i i' : Fin k, blk i = blk i' → i ≠ i' → α i ≠ α i')
          (h : Fin k → ℕ),
        ∃ (ε_perm : ℤ)
          (I_fusion : ∀ (j : Fin s) (e : ℕ),
            ((i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) → StrictPart e → K),
          -- Sign of cluster-grouping permutation
          (ε_perm = 1 ∨ ε_perm = -1) ∧
          (Monotone blk → ε_perm = 1) ∧
          -- Singleton cluster at offset `0` is the identity map
          (∀ (j : Fin s) (i₀ : Fin k) (h_sing : ∀ i : Fin k, blk i = j ↔ i = i₀)
              (_hα₀ : α i₀ = 0) (e : ℕ)
              (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1))
              (E : StrictPart e),
            I_fusion j e I_j E =
              if E.1 = (I_j ⟨i₀, (h_sing i₀).mpr rfl⟩).1 then 1 else 0) ∧
          -- Two-point cluster `{i₀ < i₁}` at offsets `(0, 1)` matches `Int.cast ∘ twoPtFusion`
          (∀ (j : Fin s) (i₀ i₁ : Fin k) (_hlt : i₀ < i₁)
              (h_pair : ∀ i : Fin k, blk i = j ↔ i = i₀ ∨ i = i₁)
              (_hα₀ : α i₀ = 0) (_hα₁ : α i₁ = 1) (e : ℕ)
              (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1))
              (E : StrictPart e),
            I_fusion j e I_j E =
              (twoPtFusion e (h i₁) (h i₀)
                (I_j ⟨i₀, (h_pair i₀).mpr (Or.inl rfl)⟩)
                (I_j ⟨i₁, (h_pair i₁).mpr (Or.inr rfl)⟩) E : K)) ∧
          -- Exact rational, pointwise, and formal power-series Laurent expansion for every `p`
          (∀ (p : Fin s → K) (_hp : Function.Injective p),
            let Q : Polynomial K :=
              ∏ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
                (Polynomial.C (p (blk x.1) - p (blk x.2)) +
                  Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^ ((∑ i : Fin k, h i) / 2)
            Q.eval 0 ≠ 0 ∧
            (∀ w : K, Function.Injective (fun i : Fin k => p (blk i) + w * α i) →
              Q.eval w ≠ 0) ∧
            ∃ P : (∀ i : Fin k, StrictPart (h i)) → Polynomial K,
              ∀ I : ∀ i : Fin k, StrictPart (h i),
                (algebraMap (Polynomial K) (RatFunc K) (P I) =
                  algebraMap (Polynomial K) (RatFunc K) Q *
                    (RatFunc.X ^ ((∑ i : Fin k, h i) / 2)) *
                    pfaffianList
                      (cauchyPairEntry (fun i : Fin k =>
                        RatFunc.C (p (blk i)) + RatFunc.X * RatFunc.C (α i)))
                      (cauchyVerts I)) ∧
                (∀ w : K, Function.Injective (fun i : Fin k => p (blk i) + w * α i) →
                  (P I).eval w =
                    Q.eval w * w ^ ((∑ i : Fin k, h i) / 2) *
                      pfaffianList
                        (cauchyPairEntry (fun i : Fin k => p (blk i) + w * α i))
                        (cauchyVerts I)) ∧
                ((P I : PowerSeries K) =
                  (Q : PowerSeries K) *
                    PowerSeries.mk (fun n : ℕ =>
                      (ε_perm : K) *
                        ∑ e : Fin s → Fin (2 * n + 1),
                          if ∑ j : Fin s, (e j).1 = 2 * n then
                            ∑ E : ∀ j : Fin s, StrictPart (e j).1,
                              pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
                                ∏ j : Fin s, I_fusion j (e j).1 (fun i => I i.1) (E j)
                          else 0)))) ∧
      -- (2) Two-point surjectivity over `ℤ`
      (∀ (e g : ℕ) (A : StrictPart e) (B : StrictPart g),
        let M : ℕ := e + g + Nat.sqrt (4 * e * g) + Nat.sqrt e + Nat.sqrt g
        ∃ c : ∀ h : Fin (M + 1), StrictPart h.1 → ℤ,
          ∀ (A' : StrictPart e) (B' : StrictPart g),
            ∑ h : Fin (M + 1), ∑ H : StrictPart h.1,
              c h H * twoPtFusion e g h.1 H B' A' =
                if A' = A ∧ B' = B then (1 : ℤ) else 0) := by
  sorry

end SimpleOmega94
