-- Prove2me | Theorems.hex_f8.hex_9d.Thm_GeneralQPA_corollary_S5_27
-- name    : GeneralQPA.corollary_S5_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:27.203044+00:00
-- url     : https://prove2.me/theorems/f89d31a2-95f5-53a4-870c-ce5eb0282af8
-- title:
--   Corollary S5.27 (corrected: positivity of the Schur polynomial on the zero-convention side) — splitting Weyl averages of (upper-row) × (lower-row) occupancy functions
-- statement:
--   Let $[\varsigma]$ be a Young diagram, $1\le k\le d$, $p\in\mathbb R^d_{\ge0}$, and let $\#_{c,i}$ denote the number of entries $c$ in row $i$ of a Weyl tableau. If $D:\mathbb Z^{k-1}_{\ge0}\to\mathbb R_{\ge0}$ is nonincreasing and $I:\mathbb Z^{d-k+1}_{\ge0}\to\mathbb R_{\ge0}$ nondecreasing in each argument, then
--
--   $$\big\langle D(\#_{d,1},\dots,\#_{d,k-1})\,I(\#_{d,k},\dots,\#_{d,d})\big\rangle_{W(p,[\varsigma])}\ge\big\langle D(\#_{k,1},\dots,\#_{k,k-1})\big\rangle_{W((p_1,\dots,p_{k-1},p_d),[\Delta_{1,k},\dots,\Delta_{k,k}])}\,\big\langle I(\#_{d-k+1,1},\dots,\#_{d-k+1,d-k+1})\big\rangle_{W((p_k,\dots,p_d),[\varsigma_k,\dots,\varsigma_d])}.$$
--
--   If instead $I$ (on the upper rows) is nondecreasing and $D$ (on the lower rows) nonincreasing, the inequality holds in the opposite direction. These splittings yield the sector-wise lower and upper bounds of Theorem S5.32.
--
--   **Formalization Note** The first inequality is asserted when $s_{[\varsigma]}(p)>0$ and the second when $s_{[\Delta_{1,k},\dots,\Delta_{k,k}]}(p_1,\dots,p_{k-1},p_d)>0$. Otherwise the zero convention for Weyl averages (Remark S5.10, (S282)) makes the printed inequality false: $d=2$, $k=2$, $p=(0,1)$, $[\varsigma]=[1,1]$, $D\equiv I\equiv1$ gives $0\ge1$ in (S398); $d=3$, $k=2$, $p=(0,1,0)$, $[\varsigma]=[1,0,0]$, $I\equiv D\equiv1$ gives $1\le0$ in (S400).
--
--   Differences from the source:
--   - correction: (S398) and (S400) for every p ∈ ℝ^d_{≥0} → (S398) assumes s_{[ς]}(p) > 0, (S400) assumes s_{[∆_{1,k},…,∆_{k,k}]}(p_1,…,p_{k−1},p_d) > 0; reason: counterexamples d = 2, k = 2, p = (0, 1), [ς] = [1, 1] for (S398) and d = 3, k = 2, p = (0, 1, 0), [ς] = [1, 0, 0] for (S400), with D ≡ I ≡ 1; the proof divides by these Schur polynomials (through Theorems S5.13 and S5.25); the cases excluded are exactly those where one side is the 0 convention
--   - encoding: Weyl tableaux, #_{c,i} → GT patterns, #_{c,i} = w_{i,c} − w_{i,c−1}; reason: the standard bijection
--   - encoding: [∆|^k_1] = [∆_{1,k}, …, ∆_{k,k}] and [ς|^d_k] → the k-row diagram (ς_i − ς_k)_{i ≤ k} and the (d − k + 1)-row diagram (ς_k, …, ς_d), each with its own alphabet; reason: as defined after Eq. (S400)
--   - reading: 'YDs' and p → ordinary diagrams and p ∈ ℝ^d_{≥0}; reason: Weyl distributions with nonnegative weights
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S5.27, p. 55 (PDF 71)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S5.27 (Splitting averages for YDs), PDF 71. Let `[ς]` be a Young diagram, `1 ≤ k ≤ d`,
`D : ℤ_{≥0}^{k−1} → ℝ_{≥0}` nonincreasing and `I : ℤ_{≥0}^{d−k+1} → ℝ_{≥0}` nondecreasing in each argument.
With `#_{d,i}` the number of entries `d` in row `i`:
`⟨D(#_{d,1..k−1}) I(#_{d,k..d})⟩_{W(p,[ς])} ≥ ⟨D(#_{k,1..k−1})⟩_{W((p_1..p_{k−1},p_d),[∆_{1,k},…,∆_{k,k}])}
⟨I(#_{d−k+1,1..d−k+1})⟩_{W((p_k..p_d),[ς_k..ς_d])}` (Eq. (S398)); with `I` nondecreasing on the upper rows
and `D` nonincreasing on the lower rows the inequality is reversed (Eq. (S400)). `p ≥ 0`.
**Corrected:** (S398) is stated when `s_{[ς]}(p) > 0` and (S400) when the upper-row Schur polynomial
`s_{[∆_{1,k},…,∆_{k,k}]}(p_1,…,p_{k−1},p_d) > 0`. Otherwise the paper's convention (Remark S5.10, (S282))
sets the corresponding average to `0` and the printed inequality fails: (S398) at `d = 2`, `k = 2`,
`p = (0, 1)`, `[ς] = [1, 1]`, `D ≡ I ≡ 1` (`1 ≤ 0`); (S400) at `d = 3`, `k = 2`, `p = (0, 1, 0)`,
`[ς] = [1, 0, 0]`, `I ≡ D ≡ 1` (`1 ≤ 0`). -/
theorem corollary_S5_27 {d : ℕ} (ς : YD d) (hς : IsYD ς) (hς0 : ∀ i, 0 ≤ ς i) (k : Fin d)
    (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) :
    let top : Fin d := ⟨d - 1, by have := k.isLt; omega⟩
    let upperShape : YD (k.val + 1) := fun i => ς ⟨i.val, by have := k.isLt; have := i.isLt; omega⟩ - ς k
    let upperSpec : Fin (k.val + 1) → ℝ := fun i => if i.val < k.val then p ⟨i.val, by have := k.isLt; have := i.isLt; omega⟩ else p top
    let upperLast : Fin (k.val + 1) := ⟨k.val, by omega⟩
    let lowerShape : YD (d - k.val) := fun i => ς ⟨k.val + i.val, by have := k.isLt; have := i.isLt; omega⟩
    let lowerSpec : Fin (d - k.val) → ℝ := fun i => p ⟨k.val + i.val, by have := k.isLt; have := i.isLt; omega⟩
    let lowerLast : Fin (d - k.val) := ⟨d - k.val - 1, by have := k.isLt; omega⟩
    let cntTop : (Fin d → Fin d → ℤ) → Fin k.val → ℕ := fun w i => (symRowCount w top ⟨i.val, by have := k.isLt; have := i.isLt; omega⟩).toNat
    let cntBot : (Fin d → Fin d → ℤ) → Fin (d - k.val) → ℕ :=
      fun w i => (symRowCount w top ⟨k.val + i.val, by have := k.isLt; have := i.isLt; omega⟩).toNat
    (∀ (Dn : (Fin k.val → ℕ) → ℝ) (In : (Fin (d - k.val) → ℕ) → ℝ),
      (∀ a, 0 ≤ Dn a) → (∀ a, 0 ≤ In a) → (∀ a b, (∀ i, a i ≤ b i) → Dn b ≤ Dn a) →
      (∀ a b, (∀ i, a i ≤ b i) → In a ≤ In b) →
      0 < schurPoly ς p →
      weylAvg upperShape upperSpec
          (fun w => Dn fun i => (symRowCount w upperLast ⟨i.val, by have := k.isLt; have := i.isLt; omega⟩).toNat) *
        weylAvg lowerShape lowerSpec
          (fun w => In fun i => (symRowCount w lowerLast i).toNat) ≤
      weylAvg ς p (fun w => Dn (cntTop w) * In (cntBot w))) ∧
    (∀ (In : (Fin k.val → ℕ) → ℝ) (Dn : (Fin (d - k.val) → ℕ) → ℝ),
      (∀ a, 0 ≤ In a) → (∀ a, 0 ≤ Dn a) → (∀ a b, (∀ i, a i ≤ b i) → In a ≤ In b) →
      (∀ a b, (∀ i, a i ≤ b i) → Dn b ≤ Dn a) →
      0 < schurPoly upperShape upperSpec →
      weylAvg ς p (fun w => In (cntTop w) * Dn (cntBot w)) ≤
        weylAvg upperShape upperSpec
            (fun w => In fun i => (symRowCount w upperLast ⟨i.val, by have := k.isLt; have := i.isLt; omega⟩).toNat) *
          weylAvg lowerShape lowerSpec
            (fun w => Dn fun i => (symRowCount w lowerLast i).toNat)) := by sorry

end GeneralQPA
