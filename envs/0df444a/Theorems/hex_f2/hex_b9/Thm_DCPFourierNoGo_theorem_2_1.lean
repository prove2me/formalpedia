-- Prove2me | Theorems.hex_f2.hex_b9.Thm_DCPFourierNoGo_theorem_2_1
-- name    : DCPFourierNoGo.theorem_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:06.420695+00:00
-- url     : https://prove2.me/theorems/f2b91516-3594-522a-bae8-b3ddddd0ba8d
-- title:
--   Theorem 2.1 — digests of the Fourier labels hide the least-significant bit of the DCP secret
-- statement:
--   Throughout, $n\ge1$ and $N=2^n$. Run Steps 1 and 2 of Regev's template on $m$ Fourier samples: the labels $y\in\mathbb Z_N^m$ are uniform, $z=f^1_y(b)$ is measured, and the post-measurement state is $|\psi^2_{y,z,d}\rangle\propto\sum_{h\in\{0,1\}}\sum_{b:\langle y,b\rangle=z+hN/2}(-1)^{dh}|b,h\rangle$. Fix digest functions $H_1,\dots,H_m:\mathbb Z_N\to[K]$, chosen independently of the secret and the samples. Then every algorithm that uses only
--
--   * the classical information $(H_1(y_1),\dots,H_m(y_m))$ and $z$, and
--   * the quantum state $|\psi^2_{y,z,d}\rangle$,
--
--   that is, every algorithm acting on the state $\rho_d$ of Section 4.1, distinguishes the case where the least-significant bit of $d$ is $0$ from the case where it is $1$ with advantage (Definition 3.1) at most
--
--   $$
--   m\sqrt{\frac KN}.
--   $$
--
--   For polynomially many samples and digests of $\log_2K\le n-\omega(\log n)$ bits per label, the bound is negligible: an algorithm following Regev's template must keep almost all the information in the Fourier labels.
--
--   **Formalization Note** The global phase $\omega_N^{dz}$ is dropped, as on p. 3; it cancels in the density matrix. The classical register is diagonal in $\rho_d$.
--
--   Differences from the source:
--   - encoding: "any algorithm that uses only the following information" → an arbitrary finite-outcome POVM on the input system (published ShadowTomography.QuantumLB.POVM) with the advantage of Definition 3.1; reason: any algorithm (unitaries, ancillas, channels, intermediate measurements, classical post-processing) followed by its output induces such a POVM on its input, and every POVM is such an algorithm; same instances
--   - reading: "the cases where the least-significant bit of d is 0 vs. 1" → any two secrets d₀, d₁ ∈ Z_N with d₀ even and d₁ odd; reason: the state depends on d only through (−1)^{dh}, i.e. through d mod 2 (p. 3); Section 4 writes d ∈ {0,1}, which is the case d₀ = 0, d₁ = 1
--   - generalization: samples indexed by i ∈ [m] → samples indexed by an arbitrary finite type ι, m = |ι|; reason: ι = Fin m is the paper's case
--   - encoding: [K] = {1,…,K} → Fin K = {0,…,K−1}; reason: relabelling of a finite set; no instance changes
--   - encoding: (−1)^{d(f⁰_y(b) − f⁰_y(b′))} → (−1)^{d f⁰_y(b)} · (−1)^{d f⁰_y(b′)}; reason: equal for all integers since (−1)^{−k} = (−1)^k
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Theorem 2.1, p. 4 (proof in Section 4.1, pp. 7-9)

import Mathlib
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM
import Definitions.hex_cf.hex_fb.Def_DCPFourierNoGo_Advantage
import Definitions.hex_8e.hex_b8.Def_DCPFourierNoGo_RegevState

namespace DCPFourierNoGo

open ShadowTomography.QuantumLB

/-- **Theorem 2.1** (arXiv:2609.40062v1, p. 4). Let `n ≥ 1`, `N = 2^n`, let the `m` Fourier
samples be indexed by a finite set `ι` (`m = |ι|`), and fix arbitrary digest functions
`H_j : Z_N → [K]`, `j ∈ ι`. Let `d₀, d₁ ∈ Z_N` be secrets with least-significant bit `0` and `1`.
Then every algorithm that is given only the classical information `(H_1(y_1), …, H_m(y_m)), z`
and the post-Step-2 state `|ψ²_{y,z,d}⟩` (the state `ρ_d` of Section 4.1), modelled as an
arbitrary POVM `P` with finite output space `U`, distinguishes `d₀` from `d₁` with
advantage (Definition 3.1) at most `m √(K/N)`. -/
theorem theorem_2_1 {ι : Type} [Fintype ι] [DecidableEq ι] (n K : ℕ) (hn : 1 ≤ n)
    (H : ι → ZMod (2 ^ n) → Fin K) (d₀ d₁ : ZMod (2 ^ n))
    (hd₀ : d₀.val % 2 = 0) (hd₁ : d₁.val % 2 = 1)
    {U : Type} [Fintype U] (P : POVM U (InSpace ι K n)) :
    advantage P (rho H d₀) (rho H d₁) ≤
      (Fintype.card ι : ℝ) * Real.sqrt ((K : ℝ) / 2 ^ n) := by sorry

end DCPFourierNoGo
