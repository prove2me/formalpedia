-- Prove2me | Theorems.hex_f2.hex_23.Thm_ModiDiscord_goblin_local_work
-- name    : ModiDiscord.goblin_local_work
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:24.077688+00:00
-- url     : https://prove2.me/theorems/f2235fa5-3ffa-57d7-ae77-220b94b6bb2a
-- title:
--   Sec. II.I.4, Eqs. (41)-(42) — for goblins the work $W_l$ is reached with rank-one measurements, is convex, and is maximised by a rank-one extremal POVM (corrected: Eq. (42) $E^{(2)}$ read $E^{(0)}$)
-- statement:
--   For every finite-dimensional state $\rho_{AB}$, with $W_l$ the work of Eq. (41) when goblin $A$ measures:
--   1. for measurement operators $M_a$ on $A$ and orthonormal eigenbases $\{|k\rangle_a\}$ of the post-measurement states $\rho_{A|a}=M_a\rho_AM_a^\dagger/p_a$, the operators $N_{ka}=\Pi_{k|a}M_a$ have rank-one POVM elements; the page's refined protocol (pure post-measurement states of $A$, goblin $B$ using $\rho_{B|a}$, the record $(a,k)$ erased at cost $S(\{p_{ka}\})$) gives exactly $W_l(\{M_a\})$; and $W_l$ of the rank-one measurement $\{N_{ka}\}$ itself is at least $W_l(\{M_a\})$;
--   2. (Eq. (42)) for instruments $\mathcal E^{1},\mathcal E^{0}$ with the same outcomes and $p\in[0,1]$, $W_l(p\mathcal E^{1}+(1-p)\mathcal E^{0})\le pW_l(\mathcal E^{1})+(1-p)W_l(\mathcal E^{0})$;
--   3. the supremum of $W_l$ over all finite-outcome instruments of $A$ is attained by a rank-one POVM $\{E_a\}$, extreme in its POVM set, measured with any operators $M_a$ with $M_a^\dagger M_a=E_a$.
--
--   Differences from the source:
--   - correction: Eq. (42): W_l({E_a}) ≤ p W_l({E^(1)_a}) + (1 − p) W_l({E^(2)_a}) → (1 − p) · workLocal ρ K₀; reason: typo: the nonextremal POVM two lines above is E_a = p E^(1)_a + (1 − p) E^(0)_a
--   - reading: 'the overall rank-one POVM gives the same net work gain as Eq. (41)' → equality for the page's refined protocol (B uses ρ_{B|a}, erasure S({p_ka})) and W_l(M) ≤ W_l(N) for Eq. (41) evaluated at N; reason: Eq. (41) at N lets B use ρ_{B|ka}, which can only help: for a pure entangled ρ_AB and the one-outcome measurement M = {1}, W_l(M) = log d − 2S(ρ_A) < W_l(N) = log d − S(ρ_A); the page's equality is for its stated protocol
--   - reading: the maps ℰ_a = p ℰ^(1)_a + (1 − p) ℰ^(0)_a of measurements → instruments with several Kraus operators per outcome and their Kraus-level mixture mixInstr; reason: a mixture of single-operator measurements is not a single-operator measurement; instruments are the general measurements of p. 12
--   - reading: 'It is therefore optimal to choose extremal POVM' (rank-one by the first step) → ∃ rank-one POVM E, extreme among the POVMs with its outcome set, whose W_l equals the supremum over all instruments; reason: the optimality claim as attainment
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.I.4, Eqs. (41)-(42), p. 12

import Definitions.hex_4f.hex_5c.Def_ModiDiscord_Measurements
import Definitions.hex_b5.hex_84.Def_DattaDiscord_IsRankOnePOVM

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Rank-one extremal POVMs are optimal for goblins** (Modi et al., arXiv:1112.6238v3,
Sec. II.I.4, Eqs. (41)-(42), p. 12). For every finite-dimensional state `ρ_AB`, with `W_l` the work
of Eq. (41) when goblin `A` measures: (i) for measurement operators `M_a` on `A` and eigenbases
`{|k⟩_a}` of the post-measurement states `ρ_{A|a}`, the refined operators `N_{ka} = Π_{k|a} M_a`
have rank-one POVM elements `N_{ka}† N_{ka}`; the refined protocol of the page (pure
post-measurement states of `A`, goblin `B` using `ρ_{B|a}`, record `(a, k)` erased at cost
`S({p_{ka}})`) extracts exactly `W_l(M)`, and `W_l` of the rank-one measurement `N` itself is at
least `W_l(M)`; (ii) `W_l` is convex in the measurement: for the mixture
`ℰ_a = p ℰ¹_a + (1 − p) ℰ⁰_a` of two instruments, `W_l(ℰ) ≤ p W_l(ℰ¹) + (1 − p) W_l(ℰ⁰)`
(Eq. (42), read with `E⁰`); (iii) the supremum of `W_l` over all finite-outcome instruments of `A`
is attained by a rank-one POVM `{E_a}` that is extreme in its POVM set, measured with any operators
`M_a` with `M_a† M_a = E_a`. -/
theorem goblin_local_work {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∀ (n : ℕ) (M : Fin n → Matrix A A ℂ) (e : Fin n → OrthonormalBasis A ℂ (EuclideanSpace ℂ A)),
        ∑ a, (M a)ᴴ * M a = 1 →
        (∀ a k k', k ≠ k' → (fun x => star (e a k x)) ⬝ᵥ
            ((M a * QAlgorithms.traceRight ρ * (M a)ᴴ) *ᵥ fun x => e a k' x) = 0) →
        (∀ a k, ((basisProj (e a) k * M a)ᴴ * (basisProj (e a) k * M a)).rank ≤ 1) ∧
        Real.logb 2 (Fintype.card (A × B)) -
            ∑ ak : Fin n × A, probA ρ ((basisProj (e ak.1) ak.2 * M ak.1)ᴴ *
                (basisProj (e ak.1) ak.2 * M ak.1)) *
              QAlgorithms.vnEntropy (postState (QAlgorithms.traceRight ρ)
                (basisProj (e ak.1) ak.2 * M ak.1)) -
            ∑ a, probA ρ ((M a)ᴴ * M a) * QAlgorithms.vnEntropy (condStateB ρ ((M a)ᴴ * M a)) -
            shannon (fun ak : Fin n × A => probA ρ ((basisProj (e ak.1) ak.2 * M ak.1)ᴴ *
                (basisProj (e ak.1) ak.2 * M ak.1))) =
          workLocal ρ (fun (a : Fin n) (_ : Unit) => M a) ∧
        workLocal ρ (fun (a : Fin n) (_ : Unit) => M a) ≤
          workLocal ρ (fun (ak : Fin n × A) (_ : Unit) => basisProj (e ak.1) ak.2 * M ak.1)) ∧
    (∀ (n r₁ r₀ : ℕ) (K₁ : Fin n → Fin r₁ → Matrix A A ℂ) (K₀ : Fin n → Fin r₀ → Matrix A A ℂ)
        (p : ℝ), QAlgorithms.IsPOVM (instrPOVM K₁) → QAlgorithms.IsPOVM (instrPOVM K₀) →
        0 ≤ p → p ≤ 1 →
        workLocal ρ (mixInstr p K₁ K₀) ≤ p * workLocal ρ K₁ + (1 - p) * workLocal ρ K₀) ∧
    (∃ (n : ℕ) (E : Fin n → Matrix A A ℂ), DattaDiscord.IsRankOnePOVM E ∧ IsExtremePOVM E ∧
        ∀ M : Fin n → Matrix A A ℂ, (∀ a, (M a)ᴴ * M a = E a) →
          workLocal ρ (fun (a : Fin n) (_ : Unit) => M a) =
            sSup {x : ℝ | ∃ (m r : ℕ) (K : Fin m → Fin r → Matrix A A ℂ),
              QAlgorithms.IsPOVM (instrPOVM K) ∧ x = workLocal ρ K}) := by sorry

end ModiDiscord
