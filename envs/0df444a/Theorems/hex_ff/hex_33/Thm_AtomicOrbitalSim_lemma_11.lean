-- Prove2me | Theorems.hex_ff.hex_33.Thm_AtomicOrbitalSim_lemma_11
-- name    : AtomicOrbitalSim.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:13.590934+00:00
-- url     : https://prove2.me/theorems/ff335a21-1de2-57d0-acc1-367fb71293e4
-- title:
--   Lemma 11: row sums $\max_p\sum_{|r_P-r_Q|>r'}|h_{pq}|=e^{-\zeta r'/4}O(g_d(N))$ and $\max_p\sum_{qrs}|h_{pqrs}|=e^{-\zeta r'/2}O(g_d(N))$
-- statement:
--   Fix $1\le d\le3$, $L\ge1$, $\beta,\zeta,\delta>0$ and $Z_{\max}$. There is $C>0$, independent of $n$, of the configuration and of $r'$, such that for every $n$, all nuclei, charges and orbitals as in Lemma 10, every $r'\ge0$ and every orbital $p$, with $N=nL$:
--   $$\sum_{q:\ |r_P-r_Q|>r'}|h_{pq}|\le Ce^{-\zeta r'/4}g_d(N),\qquad\sum_{\substack{q,r,s:\ |r_P-r_Q|>r'\\ |r_R-r_S|>r'}}|h_{pqrs}|\le Ce^{-\zeta r'/2}g_d(N),$$
--   where $g_d(N)=\log N$ if $d=1$ and $N^{(d-1)/d}$ if $d>1$.
--
--   Differences from the source:
--   - generalization: an atomic-orbital set (Definition 1, which includes λ_min(S) ≥ A) → normalized functions in L²(ℝ³) with the decay property (2) around their nucleus; no λ_min hypothesis; reason: the proof never uses λ_min(S) ≥ A; every atomic-orbital set satisfies the hypotheses
--   - reading: nuclei 'arranged in a d-dimensional configuration' (never defined in the paper) → IsDimConfig d r: the affine span of r_1, …, r_n has dimension ≤ d, with 1 ≤ d ≤ 3; reason: the planning reading asm-dconfig (p. 2); a d-dimensional configuration in ℝ³ is one lying in a d-dimensional affine subspace
--   - reading: kinetic part ∫ ϕ_p (−∇²/2) ϕ_q of h_pq in Eq. (1) → the weak form ½ ∫ ∇ϕ_p · ∇ϕ_q; reason: Definition 1 provides only first derivatives; the proof of Lemma 10 (p. 10) bounds exactly this form, which equals the strong form by integration by parts for twice-differentiable decaying orbitals
--   - reading: the coefficients of Eq. (1), defined for orthonormal orbitals ϕ_p → oneElectron / twoElectron evaluated at the orbitals χ_p of the given family; reason: the lemma speaks of 'the 1- and 2-electron coefficients of an atomic orbital set'
--   - encoding: charges Z ∈ [Z_max]^n with Z_max a constant (p. 3) → Z : Fin n → ℕ with 1 ≤ Z_I ≤ Z_max, Z_max bound before the constants; reason: same set of charge vectors
--   - encoding: max_p Σ … = e^{−ζr'/4} · O(g_d(N)) (and e^{−ζr'/2} · O(g_d(N))) → ∃ C > 0 (after d, L, β, ζ, δ, Z_max) with Σ … ≤ C e^{−ζr'/4} g_d(N) (resp. C e^{−ζr'/2} g_d(N)) for every n, configuration, charges, orbitals, r' ≥ 0 and p; reason: the printed '=' is an upper bound with one constant uniform in n, the configuration and r'; for n = 1 both sums are empty
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Lemma 11, p. 10

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fa.hex_7f.Def_AtomicOrbitalSim_Coefficients

set_option autoImplicit false

open MeasureTheory

namespace AtomicOrbitalSim

/-- Lemma 11 (arXiv:2610.00950v1, p. 10). Same setting as Lemma 10: fix `1 ≤ d ≤ 3`, `L ≥ 1`,
`β, ζ, δ > 0` and `Z_max`. There is `C > 0` (independent of `n`, of the configuration and of `r'`) such
that for every `n`, all admissible nuclei, charges and orbitals as in
Lemma 10, every `r' ≥ 0` and every orbital `p`:
`Σ_{q : |r_P − r_Q| > r'} |h_pq| ≤ C e^{−ζr'/4} g_d(N)` and
`Σ_{q, r, s : |r_P − r_Q| > r', |r_R − r_S| > r'} |h_pqrs| ≤ C e^{−ζr'/2} g_d(N)`,
where `N = nL` and `g_d(N) = log N` if `d = 1`, `N^{(d−1)/d}` if `d > 1`. -/
theorem lemma_11 (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (L : ℕ) (hL : 1 ≤ L) (β ζ δ : ℝ)
    (hβ : 0 < β) (hζ : 0 < ζ) (hδ : 0 < δ) (Zmax : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (r : Fin n → E3) (Z : Fin n → ℕ) (χ : Fin n × Fin L → E3 → ℝ),
        IsSeparated r δ → IsDimConfig d r →
        (∀ I, 1 ≤ Z I ∧ Z I ≤ Zmax) →
        (∀ p, MemLp (χ p) 2) → (∀ p, ∫ x, χ p x ^ 2 = 1) →
        (∀ I i, HasDecay (χ (I, i)) (r I) β ζ) →
        ∀ r' : ℝ, 0 ≤ r' → ∀ p : Fin n × Fin L,
          (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
              |oneElectron r Z χ p q| ≤
            C * Real.exp (-ζ * r' / 4) * gd d (n * L)) ∧
          (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin L => r' < ‖r p.1 - r q.1‖),
            ∑ s ∈ (Finset.univ : Finset (Fin n × Fin L)),
              ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin L => r' < ‖r s.1 - r t.1‖),
                |twoElectron χ p q s t| ≤
            C * Real.exp (-ζ * r' / 2) * gd d (n * L)) := by sorry

end AtomicOrbitalSim
