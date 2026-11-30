-- Prove2me | Theorems.hex_dc.hex_ef.Thm_IDPDilation_idp_of_column_map
-- name    : IDPDilation.idp_of_column_map
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:22.449049+00:00
-- url     : https://prove2.me/theorems/dcef7344-9fa1-5210-a002-bba7565f05f5
-- title:
--   The IDP is inherited under adding and duplicating columns (Ligthart, Claim 8.1)
-- statement:
--   Let $\hat A\in\mathbb Z^{\sigma\times\tau'}$ be an integer matrix, $M\in\mathbb Z_{\ge0}$ and $b\in\mathbb Z^{\sigma}$. Let $\varphi:\tau\to\tau'$ be any map between finite column index sets, and let $A$ be the matrix with columns $A_{\cdot j}=\hat A_{\cdot\varphi(j)}$. Thus every column of $A$ is a column of $\hat A$, possibly repeated, and some columns of $\hat A$ may be unused.
--
--   Suppose that $\{\hat x\ge0:\hat A\hat x=Mb\}$ has the integer decomposition property: for every $k\ge0$, every $\hat x\in\mathbb Z^{\tau'}_{\ge0}$ with $\hat A\hat x=kMb$ is a sum $\hat x=\hat x^1+\dots+\hat x^k$ of vectors $\hat x^l\in\mathbb Z^{\tau'}_{\ge0}$ with $\hat A\hat x^l=Mb$.
--
--   Then $\{x\ge0: Ax=Mb\}$ has the integer decomposition property as well. That is, for every $k\ge0$ and every $x\in\mathbb Z^{\tau}_{\ge0}$ with
--
--   $$Ax=kM\,b,$$
--
--   there are $x^1,\dots,x^k\in\mathbb Z^{\tau}_{\ge0}$ with $Ax^l=Mb$ for all $l$ and $x=x^1+\dots+x^k$.
--
--   The claim reduces the IDP of an arbitrary matrix with bounded entries to the IDP of a single matrix that contains every possible column exactly once. This is the first step in proving that matrices with entries in $\{-\Delta,\dots,\Delta\}$ have the IDP after a bounded dilation.
--
--   **Formalization Note** $A$ is `Ahat.submatrix id φ`. Ligthart's two elementary operations, adding one column and removing one duplicate column, are covered at once by an arbitrary column map $\varphi$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 9, Claim 8.1 (in the proof of Lemma 8). Generalized form: removing columns and merging duplicate columns are combined into a single column map φ, so that A = Â·(columns selected by φ).

import Mathlib

open Matrix

namespace IDPDilation

theorem idp_of_column_map {σ τ τ' : Type} [Fintype τ] [Fintype τ'] [DecidableEq τ']
    (Ahat : Matrix σ τ' ℤ) (φ : τ → τ') (M : ℕ) (b : σ → ℤ)
    (h : ∀ (k : ℕ) (xh : τ' → ℤ), 0 ≤ xh → Ahat *ᵥ xh = ((k * M : ℕ) : ℤ) • b →
      ∃ xs : Fin k → τ' → ℤ, (∀ l, 0 ≤ xs l ∧ Ahat *ᵥ xs l = (M : ℤ) • b) ∧ ∑ l, xs l = xh)
    (k : ℕ) (x : τ → ℤ) (hx : 0 ≤ x) (hAx : Ahat.submatrix id φ *ᵥ x = ((k * M : ℕ) : ℤ) • b) :
    ∃ xs : Fin k → τ → ℤ, (∀ l, 0 ≤ xs l ∧ Ahat.submatrix id φ *ᵥ xs l = (M : ℤ) • b) ∧
      ∑ l, xs l = x := by sorry

end IDPDilation
