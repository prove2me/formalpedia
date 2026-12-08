-- Prove2me | Theorems.hex_df.hex_e1.Thm_FermiLindbladLearn_lemma_E_1
-- name    : FermiLindbladLearn.lemma_E_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:39:32.625044+00:00
-- url     : https://prove2.me/theorems/dfe192b1-c665-5163-ae60-3d9fc69d28d8
-- title:
--   Lemma E.1 — adaptive exposure bound $\mathrm{TV}(P_+,P_-)\le2|\theta|\sqrt{Q_{\mathrm{evol}}}$ for $Q_{\mathrm{evol}}<1/(64\theta^2)$
-- statement:
--   Let $\theta\in\mathbb R\setminus\{0\}$ and $H_0,W$ Hermitian with $W^2=1$ and $[H_0,W]=0$. For $H_\pm=H_0\pm\theta W$, let $P_\pm$ be the transcript laws under $\mathcal L_\pm=-i[H_\pm,\cdot]$ of any protocol of Appendix E (fresh system–reference inputs, adaptively chosen evolution times, joint measurements). If $Q_{\mathrm{evol}}<1/(64\theta^2)$, then $\mathrm{TV}(P_+,P_-)\le2|\theta|\sqrt{Q_{\mathrm{evol}}}$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: transcripts of a protocol with at most $N$ samples; total variation distance → a `FreshProtocol` with exactly $N$ samples (zero-time padding, as in the proof), outcome measures from published instruments, TV as the supremum over measurable decision rules of the difference of acceptance probabilities; reason: the padding is the paper's own; the supremum over measurable events is the total variation distance
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma E.1, p. 44

import Mathlib
import Definitions.hex_bd.hex_a1.Def_FermiLindbladLearn_LowerBound
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma E.1 (Adaptive exposure bound), arXiv:2610.00448v1, p. 44. Let `θ ∈ ℝ ∖ {0}` and let
`H₀, W` be Hermitian with `W² = 1` and `[H₀, W] = 0`. For `H_± = H₀ ± θW`, let `P_±` be the
transcript laws, under `e^{−itH_±}(·)e^{itH_±}`, of any adaptive protocol of Appendix E (fresh
system–reference inputs, adaptively chosen times, joint measurements). If `Q_evol < 1/(64θ²)`,
then `TV(P₊, P₋) ≤ 2|θ| √Q_evol`. -/
theorem lemma_E_1 {m : ℕ} (θ : ℝ) (hθ : θ ≠ 0) (H0 W : MOp m) (hH0 : H0.IsHermitian)
    (hW : W.IsHermitian) (hW2 : W * W = 1) (hcomm : H0 * W = W * H0)
    {Ω : Type} [MeasurableSpace Ω] (p : FreshProtocol m Ω) (tmax : ℝ) (hp : p.Admissible tmax)
    (hQ : Qevol p < 1 / (64 * θ ^ 2)) :
    freshTV p (hamSuper (H0 + (θ : ℂ) • W)) (hamSuper (H0 - (θ : ℂ) • W)) ≤
      2 * |θ| * Real.sqrt (Qevol p) := by sorry

end FermiLindbladLearn
