-- Prove2me | Theorems.hex_f4.hex_ea.Thm_IDPDilation_augment_dual_treedepth
-- name    : IDPDilation.augment_dual_treedepth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:15.783054+00:00
-- url     : https://prove2.me/theorems/f4ea60a3-42c0-5430-ac43-8794a69fa71b
-- title:
--   Appending an identity matrix does not increase dual treedepth (Koutecký–Lassota–Ligthart, proof of Proposition 11)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ and let $[A\ I]$ be the matrix obtained by appending the $m\times m$ identity matrix. For every set $S$ of rows and every $d\in\mathbb Z_{\ge0}$: if the dual graph of $A$ restricted to $S$ has treedepth at most $d$, then so does the dual graph of $[A\ I]$ restricted to $S$; in particular
--
--   $$\operatorname{td}_D([A\ I])\le\operatorname{td}_D(A)\le\operatorname{td}_D(A)+1 .$$
--
--   The source states the weaker bound $\operatorname{td}_D([A\ I])\le\operatorname{td}_D(A)+1$, which is what the proof of Proposition 11 needs: the $n$-fold solver of [HKLV25] and the IDP dilation of [Lig26, Corollary 13] are applied to $[A\ I]$ with treedepth parameter $d+1$. The stronger statement holds because each identity column is nonzero in a single row, so it creates no edge of the dual graph.
--
--   **Formalization Note** Dual treedepth is the published definition `IDPDilation.DualTDLe` (recursive characterization on a row set), and $[A\ I]$ is the platform's `augment A`. Both the source's bound $d+1$ and the sharper bound $d$ are stated.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 18, proof of Proposition 11: 'The primal or dual treedepth of [A, I] is at most one greater than the primal or dual treedepth of A respectively.' (dual case)

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem augment_dual_treedepth {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℕ) (S : Finset (Fin m))
    (h : DualTDLe A d S) : DualTDLe (augment A) d S ∧ DualTDLe (augment A) (d + 1) S := by sorry

end IDPDilation
