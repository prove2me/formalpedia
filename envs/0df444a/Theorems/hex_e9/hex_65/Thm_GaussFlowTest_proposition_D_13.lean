-- Prove2me | Theorems.hex_e9.hex_65.Thm_GaussFlowTest_proposition_D_13
-- name    : GaussFlowTest.proposition_D_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:06.194143+00:00
-- url     : https://prove2.me/theorems/e9655b31-8fcf-5165-b4e5-4271f8e4e522
-- title:
--   Proposition D.13 — separation conditions $U_2(a^2)<\ell_\kappa(b^2)$, $U_3(a^2)<\frac49\ell_B(b^2)$, $U_4(a^2)<\ell_B(b^2)$ and the resulting tolerant tests
-- statement:
--   Let $0\le a<b\le1$ and $0<\delta<1$. The near bounds $U_q(x)$, $x\in[0,a^2]$, and the far bounds, $x\in[b^2,1]$, are strictly separated iff $U_2(a^2)<\ell_\kappa(b^2)$ (D.151) ($\kappa=1/8,1/6,1/8,1/4$ for $G_F,S,G_0,C$), resp. $U_3(a^2)<\frac49\ell_B(b^2)$ (D.152) and $U_4(a^2)<\ell_B(b^2)$ (D.153) for the three-copy and four-copy difference tests for $G$. Under each condition, the threshold rule of Proposition C.1 with $\mathcal U$ and $L$ the two sides, $M=\lceil8L(L-\mathcal U)^{-2}\log(2/\delta)\rceil$ blocks of $q=2,3,4$ copies, is an $(a,b)$ tolerant test with each error at most $\delta/2$.
--
--   Differences from the source:
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
--   - reading: 'These conditions characterize separation by the stated bounds' → the existence of $\mathcal U<L$ separating the near upper bounds on $[0,a^2]$ from the far lower bounds on $[b^2,1]$ iff the condition; reason: the bounds are monotone, so separation reduces to the endpoint inequality
-- source:
--   arXiv:2609.40270v1, Proposition D.13, p. 41

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Proposition D.13** (separation conditions for the basic tests), arXiv:2609.40270v1, p. 41.
Let `0 ≤ a < b ≤ 1`, `0 < δ < 1`. The near bound `U_q(d²)` on `[0, a²]` and the far bound on
`[b², 1]` are strictly separated iff `U₂(a²) < ℓ_κ(b²)` (D.151), `κ = 1/8, 1/6, 1/8, 1/4` for
`G_F, S, G0, C`, resp. `U₃(a²) < (4/9)ℓ_B(b²)` (D.152), `U₄(a²) < ℓ_B(b²)` (D.153) for the three-copy
and four-copy difference tests for `G`. Under each condition Proposition C.1 (threshold
`(𝒰 + L)/2`, `M = ⌈8L/(L − 𝒰)² log(2/δ)⌉` blocks of `q = 2, 3, 4` copies, `𝒰` and `L` the two sides)
gives an `(a, b)` tolerant test with each error at most `δ/2`. -/
theorem proposition_D_13 (a b δ : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ κ : ℝ, (κ = 1 / 8 ∨ κ = 1 / 6 ∨ κ = 1 / 4) →
      ((∃ U L : ℝ, U < L ∧ (∀ x ∈ Set.Icc 0 (a ^ 2), Uq 2 x ≤ U) ∧
          ∀ x ∈ Set.Icc (b ^ 2) 1, L ≤ ellK κ x) ↔ Uq 2 (a ^ 2) < ellK κ (b ^ 2))) ∧
    ((∃ U L : ℝ, U < L ∧ (∀ x ∈ Set.Icc 0 (a ^ 2), Uq 3 x ≤ U) ∧
        ∀ x ∈ Set.Icc (b ^ 2) 1, L ≤ 4 / 9 * ellB x) ↔ Uq 3 (a ^ 2) < 4 / 9 * ellB (b ^ 2)) ∧
    ((∃ U L : ℝ, U < L ∧ (∀ x ∈ Set.Icc 0 (a ^ 2), Uq 4 x ≤ U) ∧
        ∀ x ∈ Set.Icc (b ^ 2) 1, L ≤ ellB x) ↔ Uq 4 (a ^ 2) < ellB (b ^ 2)) ∧
    (∀ (n : ℕ) (T : Set (Ell2 (Qubits n))) (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → Qubits n))) (κ : ℝ),
      ((T = Gf n ∧ K = testGf n ∧ κ = 1 / 8) ∨ (T = slaterSet n ∧ K = testS2 n ∧ κ = 1 / 6)) →
      Uq 2 (a ^ 2) < ellK κ (b ^ 2) → ∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 →
        (distTo ψ T ≤ a → 1 - δ / 2 ≤ thresholdAccept
          ⌈8 * ellK κ (b ^ 2) / (ellK κ (b ^ 2) - Uq 2 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellK κ (b ^ 2) + Uq 2 (a ^ 2)) / 2) (rejProb K ψ)) ∧
        (b ≤ distTo ψ T → thresholdAccept
          ⌈8 * ellK κ (b ^ 2) / (ellK κ (b ^ 2) - Uq 2 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellK κ (b ^ 2) + Uq 2 (a ^ 2)) / 2) (rejProb K ψ) ≤ δ / 2)) ∧
    (∀ (n : ℕ) (T : Set (Ell2 (Fin n → ℕ))) (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → Fin n → ℕ))) (κ : ℝ),
      ((T = Gb0 n ∧ K = testG0q n 2 ∧ κ = 1 / 8) ∨ (T = Coh n ∧ K = testCq n 2 ∧ κ = 1 / 4)) →
      Uq 2 (a ^ 2) < ellK κ (b ^ 2) → ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
        (distTo ψ T ≤ a → 1 - δ / 2 ≤ thresholdAccept
          ⌈8 * ellK κ (b ^ 2) / (ellK κ (b ^ 2) - Uq 2 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellK κ (b ^ 2) + Uq 2 (a ^ 2)) / 2) (rejProb K ψ)) ∧
        (b ≤ distTo ψ T → thresholdAccept
          ⌈8 * ellK κ (b ^ 2) / (ellK κ (b ^ 2) - Uq 2 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellK κ (b ^ 2) + Uq 2 (a ^ 2)) / 2) (rejProb K ψ) ≤ δ / 2)) ∧
    (∀ n : ℕ, Uq 3 (a ^ 2) < 4 / 9 * ellB (b ^ 2) → ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
        (distTo ψ (Gb n) ≤ a → 1 - δ / 2 ≤ thresholdAccept
          ⌈8 * (4 / 9 * ellB (b ^ 2)) / (4 / 9 * ellB (b ^ 2) - Uq 3 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((4 / 9 * ellB (b ^ 2) + Uq 3 (a ^ 2)) / 2) (rejProb (testGq n 3) ψ)) ∧
        (b ≤ distTo ψ (Gb n) → thresholdAccept
          ⌈8 * (4 / 9 * ellB (b ^ 2)) / (4 / 9 * ellB (b ^ 2) - Uq 3 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((4 / 9 * ellB (b ^ 2) + Uq 3 (a ^ 2)) / 2) (rejProb (testGq n 3) ψ) ≤ δ / 2)) ∧
    (∀ n : ℕ, Uq 4 (a ^ 2) < ellB (b ^ 2) → ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
        (distTo ψ (Gb n) ≤ a → 1 - δ / 2 ≤ thresholdAccept
          ⌈8 * ellB (b ^ 2) / (ellB (b ^ 2) - Uq 4 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellB (b ^ 2) + Uq 4 (a ^ 2)) / 2) (Rdiff4 ψ)) ∧
        (b ≤ distTo ψ (Gb n) → thresholdAccept
          ⌈8 * ellB (b ^ 2) / (ellB (b ^ 2) - Uq 4 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellB (b ^ 2) + Uq 4 (a ^ 2)) / 2) (Rdiff4 ψ) ≤ δ / 2)) := by sorry

end GaussFlowTest
