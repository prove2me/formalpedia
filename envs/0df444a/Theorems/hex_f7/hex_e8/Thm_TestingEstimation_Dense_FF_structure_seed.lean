-- Prove2me | Theorems.hex_f7.hex_e8.Thm_TestingEstimation_Dense_FF_structure_seed
-- name    : TestingEstimation.Dense.FF.structure_seed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:43.180286+00:00
-- url     : https://prove2.me/theorems/f7e8ca5e-10f9-43d0-8068-9994900663fe
-- title:
--   Structure lemma: seeded best-response extension in the i.i.d.-positions model
-- statement:
--   Let $X,A$ be finite nonempty sets, $Q=|A|$, $k\ge1$, $2\le T\le N$, $\sigma\ge1$, $\varepsilon>0$, and let $P:X^k\times A^k\to[0,1]$. Partition the positions $[N]$ into $T$ blocks by $b(p)=p\bmod T$ and, for a sample $u\in X^N$ and labels $\varphi\in A^N$, define the balanced value
--
--   $$\mathrm{vb}_u(\varphi)=\mathbb E_{i\in[N]^k}\,\mathbf 1[\,b(i_1),\dots,b(i_k)\text{ distinct}\,]\;P\big(u_{i_1},\dots,u_{i_k};\varphi_{i_1},\dots,\varphi_{i_k}\big).$$
--
--   Let $\psi$ assign to every sample $u$ some labeling $\psi(u)\in A^N$. Then there exist seed positions $y_{t,r}\in[N]$ ($t<T$, $r<\sigma$) with $b(y_{t,r})\ne t$, an extender $\Phi$ which, given the seed vertices $(u_{y_{t,r}})$ and seed labels $\tau\in A^{T\times\sigma}$, assigns a label $\Phi(\cdot,\tau,b(p),u_p)$ to a position $p$ from its block and its vertex only, and a choice of seed labels $\mathrm{sel}(u)$, such that
--
--   $$\mathbb E_u\Big[\mathrm{vb}_u(\psi(u))-\mathrm{vb}_u\big(p\mapsto \Phi\big((u_{y_{t,r}}),\mathrm{sel}(u),b(p),u_p\big)\big)\Big]\le 2k\Big(\varepsilon+\frac{k^2}{\sigma}\Big)+2NQ\,e^{-2\varepsilon^2\sigma/k^2},$$
--
--   with $u$ uniform on $X^N$.
--
--   This is the structure lemma of the double-sampling method of Goldreich–Goldwasser–Ron and Barak et al., in the form of Bernasconi et al.: block by block, labels are replaced by best responses computed against a small random seed outside the block; the seed's concentration (a $(k-1)$-ary instance) controls the loss, and averaging over random seed positions fixes good deterministic ones.
--
--   **Formalization Note** Sample positions may repeat vertices (i.i.d. sampling); blocks are taken modulo $T$. The extender is a function of the seed vertices, the seed labels, the block, and the vertex of the position, which is what makes the later union bound over the $Q^{T\sigma}$ seed labelings possible.
-- source:
--   BCCFM arXiv:2608.00203, Lemma 3.2 and Section 5 (Lemmas 5.1, 5.3, 5.4, 5.6; pp. 12-18), i.i.d.-positions form; used for Theorem 3 of Carenini et al. (STOC 2027 #583, p. 16)

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

namespace TestingEstimation.Dense.FF

theorem structure_seed {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
    (k N T σ : ℕ) (hk : 1 ≤ k) (hT : 2 ≤ T) (hTN : T ≤ N) (hσ : 1 ≤ σ)
    (P : (Fin k → X) → (Fin k → A) → ℝ) (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (ψ : (Fin N → X) → Fin N → A) :
    let b : Fin N → Fin T := fun p => ⟨p.val % T, Nat.mod_lt _ (by omega)⟩
    let vb : (Fin N → X) → (Fin N → A) → ℝ := fun u φ =>
      mean (fun i : Fin k → Fin N =>
        if Function.Injective (b ∘ i) then P (u ∘ i) (φ ∘ i) else 0)
    ∃ y : Fin T → Fin σ → Fin N, (∀ t r, b (y t r) ≠ t) ∧
    ∃ Φ : (Fin T → Fin σ → X) → (Fin T → Fin σ → A) → Fin T → X → A,
    ∃ sel : (Fin N → X) → (Fin T → Fin σ → A),
      mean (fun u : Fin N → X => vb u (ψ u) -
          vb u (fun p => Φ (fun t r => u (y t r)) (sel u) (b p) (u p))) ≤
        2 * k * (ε + (k:ℝ) ^ 2 / σ) +
          2 * N * Fintype.card A * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) := by sorry

end TestingEstimation.Dense.FF
