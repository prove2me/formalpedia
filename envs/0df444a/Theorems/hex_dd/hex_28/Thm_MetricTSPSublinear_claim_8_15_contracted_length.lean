-- Prove2me | Theorems.hex_dd.hex_28.Thm_MetricTSPSublinear_claim_8_15_contracted_length
-- name    : MetricTSPSublinear.claim_8_15_contracted_length
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:58:24.100767+00:00
-- url     : https://prove2.me/theorems/dd2842f8-7cf4-4f6d-9229-961bb6b856d8
-- title:
--   Claim 8.15: contracted cells have total core length at most $2M/Q+o(M)$ (counting)
-- statement:
--   The counting in the proof of **Claim 8.15** of Azarmehr–Behnezhad, which bounds the core length of contracted cells by $\frac{2M}{Q}+o(M)$. The proof bounds three kinds of contracted cells separately: buffer cells (total length $O(|S|\ell)$), at most $n^{1-a}$ highly-populated interval cells of length at most $\ell$, and MSF-heavy interval cells with $m_P\ge Q\ell$. For the last kind, "we argue that $\sum_{P\text{ interval}}m_P\le2M$ … As a result, there are at most $2M/(Q\ell)$ MSF-heavy interval cells. Their total core length is at most $2M/Q$."
--
--   **Setting.**
--
--   1. $\mathcal I$ is the finite set of interval cells. Each $P\in\mathcal I$ has core length $0\le w(P)\le\ell$ and port-rooted MSF weight $m_P\ge0$, with $\sum_{P\in\mathcal I}m_P\le2M$.
--   2. $Q,\ell>0$.
--   3. The buffer cells $\mathcal B$ have total length $\sum_{P\in\mathcal B}w(P)\le B_0$.
--   4. The highly-populated cells $\mathcal H\subseteq\mathcal I$ number at most $N$ (in the paper $N=n^{1-a}$).
--   5. Every contracted cell is a buffer cell, a highly-populated cell, or an interval cell with $m_P\ge Q\ell$.
--
--   **Claim.**
--
--   1. The number of MSF-heavy interval cells is at most $\dfrac{2M}{Q\ell}$.
--   2. The contracted cells have total core length
--   $$\sum_{P\text{ contracted}}w(P)\ \le\ B_0+N\ell+\frac{2M}{Q}.$$
--
--   With $B_0=O(|S|\ell)=o(M)$ and $n^{1-a}\ell=o(M)$, this is Claim 8.15.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, proof of Claim 8.15 (pp.32-33)

import Mathlib

namespace MetricTSPSublinear

theorem claim_8_15_contracted_length {κ : Type} [DecidableEq κ] (Cells Con Buf Hp : Finset κ) (w m : κ → ℝ)
    (M Q ℓ Bbound : ℝ) (Nhp : ℕ)
    (hw0 : ∀ P, 0 ≤ w P) (hm0 : ∀ P ∈ Cells, 0 ≤ m P) (hsum : ∑ P ∈ Cells, m P ≤ 2 * M)
    (hQ : 0 < Q) (hℓ : 0 < ℓ) (hlen : ∀ P ∈ Cells, w P ≤ ℓ)
    (hBuf : ∑ P ∈ Buf, w P ≤ Bbound) (hHp : Hp ⊆ Cells) (hHpc : Hp.card ≤ Nhp)
    (hCon : ∀ P ∈ Con, P ∈ Buf ∨ P ∈ Hp ∨ (P ∈ Cells ∧ Q * ℓ ≤ m P)) :
    ((Cells.filter (fun P => Q * ℓ ≤ m P)).card : ℝ) ≤ 2 * M / (Q * ℓ) ∧
    ∑ P ∈ Con, w P ≤ Bbound + Nhp * ℓ + 2 * M / Q := by sorry

end MetricTSPSublinear
