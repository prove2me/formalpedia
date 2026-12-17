-- Prove2me | Theorems.hex_ff.hex_fa.Thm_BosonAntiConc_lemma_4
-- name    : BosonAntiConc.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:23.485496+00:00
-- url     : https://prove2.me/theorems/fffa2ba2-78b4-5f41-9208-5d827af735c1
-- title:
--   Lemma 4 — $g_k$ of Fock projectors: general, collision-free and fully bunched cases
-- statement:
--   Let $R\in\Phi_m^n$ be a Fock state with $n$ photons and $0\le k\le n$. Then
--   $$g_k\big(|R\rangle\langle R|\big)=\big((n-k)!\big)^2\sum_{\substack{b\in\mathbb N^m,\ |b|=n-k\\ 0\le b\le R}}\ \prod_{i=1}^m\binom{R_i}{b_i}^2 .$$
--   In particular,
--
--   1. for a collision-free state ($R_i\in\{0,1\}$ for all $i$), $g_k(|R\rangle\langle R|)=((n-k)!)^2\binom{n}{n-k}$;
--   2. for a maximally bunched state ($R=n\,e_i$, all photons in mode $i$), $g_k(|R\rangle\langle R|)=((n-k)!)^2\binom{n}{n-k}^2$.
--
--   These purities enter the closed form of the second moment of output probabilities.
--
--   Differences from the source:
--   - generalization: m ≥ 1 modes (implicit) → every m ∈ ℕ, including the degenerate m = 0; reason: at m = 0 only n = 0 occurs and both sides equal 1; for m ≥ 1 the statement is the source's
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section C 3, Lemma 4, p. 38 (Eqs. (C89)–(C91))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Lemma 4** (irrep purities for Fock states; arXiv:2604.14323v1, Lemma 4, p. 38). Let
`R ∈ Φ_m^n` and `0 ≤ k ≤ n`. Then
`g_k(|R⟩⟨R|) = ((n−k)!)² Σ_{|b| = n−k, 0 ≤ b ≤ R} ∏_{i=1}^m C(R_i, b_i)²`.
For a collision-free `R` (all `R_i ∈ {0,1}`) this is `((n−k)!)² C(n, n−k)`, and for a maximally
bunched `R` (all `n` photons in one mode) it is `((n−k)!)² C(n, n−k)²`. -/
theorem lemma_4 (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) :
    gk m n k (fockProj R) =
      (((n - k).factorial : ℂ)) ^ 2 *
        ∑ b ∈ (Finset.Nat.antidiagonalTuple m (n - k)).filter
            (fun b => ∀ i, b i ≤ (R : Fin m → ℕ) i),
          ∏ i, ((Nat.choose ((R : Fin m → ℕ) i) (b i) : ℂ)) ^ 2 ∧
    ((∀ i, (R : Fin m → ℕ) i ≤ 1) →
      gk m n k (fockProj R) =
        (((n - k).factorial : ℂ)) ^ 2 * (Nat.choose n (n - k) : ℂ)) ∧
    (∀ i : Fin m, (R : Fin m → ℕ) = Pi.single i n →
      gk m n k (fockProj R) =
        (((n - k).factorial : ℂ)) ^ 2 * (Nat.choose n (n - k) : ℂ) ^ 2) := by sorry

end BosonAntiConc
