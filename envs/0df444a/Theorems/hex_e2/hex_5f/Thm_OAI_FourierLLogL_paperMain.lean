-- Prove2me | Theorems.hex_e2.hex_5f.Thm_OAI_FourierLLogL_paperMain
-- name    : OAI.FourierLLogL.paperMain
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T22:41:07.200181+00:00
-- url     : https://prove2.me/theorems/e25f45c8-c664-5bbb-95fe-4fa728d63c5e
-- title:
--   Theorem 1.1 — Almost-everywhere convergence in L log L
-- statement:
--   OpenAI, p. 2: “**Theorem 1.1** (Almost-everywhere convergence in $L \log L$). For every complex-valued $f \in L \log L(\mathbb{T})$, there is a measurable set $N_f$ of measure zero such that $$\lim_{N \to \infty} S_N f(x) = f(x) \qquad (x \in \mathbb{T} \setminus N_f).$$ The limit is along the full sequence $N = 0, 1, 2, \dots$.”
--
--   The statement: let $f$ be a complex-valued function on $\mathbb{T} = \mathbb{R}/(2\pi\mathbb{Z})$ that is a.e. strongly measurable with respect to the normalized Haar measure $\mu$ (total mass $1$), and suppose that $x \mapsto |f(x)| \log(2 + |f(x)|)$, with the natural logarithm, is $\mu$-integrable. Then there is a measurable set $E \subseteq \mathbb{T}$ with $\mu(E) = 0$ such that for every $x \notin E$,
--   $$\sum_{k=-N}^{N} \widehat{f}(k)\, e^{ikx} \;\longrightarrow\; f(x) \qquad (N \to \infty,\ N \in \mathbb{N}),$$
--   where $\widehat{f}(k) = \int_{\mathbb{T}} e^{-ikx} f(x)\, d\mu(x)$ (`fourierCoeff`) and $e^{ikx}$ is the character `fourier k`. The limit is along all natural numbers $N$.
--
--   *Formalization note.* Membership of $f$ in the class $L \log L(\mathbb{T})$ is expressed by two hypotheses on the function $f$ itself: a.e. strong measurability and integrability of $|f| \log(2 + |f|)$. Integrability of $f$, or of the integrand $e^{-ikx} f(x)$, is neither assumed separately nor stated as a conclusion; the paper defines the coefficients and partial sums “For an integrable complex-valued function $f$” (p. 2). The coefficients are written with Mathlib's integral, which is $0$ for a non-integrable integrand.
-- source:
--   OpenAI, Almost-everywhere Fourier convergence in L log L, OpenAI Math Release preprint, September 23, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf, p. 2, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FourierLLogL.lean (result family 075), Apache License 2.0

import Definitions.hex_2a.hex_8d.Def_FourierLLogL
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Filter
open scoped BigOperators Topology

namespace OAI.FourierLLogL

theorem paperMain (f : AddCircle (2 * Real.pi) → ℂ)
    (hfm : AEStronglyMeasurable f AddCircle.haarAddCircle)
    (hfi : Integrable (fun x ↦ ‖f x‖ * Real.log (2 + ‖f x‖))
      AddCircle.haarAddCircle) :
    ∃ E : Set (AddCircle (2 * Real.pi)),
      MeasurableSet E ∧ AddCircle.haarAddCircle E = 0 ∧ ∀ x ∉ E,
        Tendsto
          (fun N : ℕ ↦
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f k * fourier k x)
          atTop (𝓝 (f x)) := by
  sorry

end OAI.FourierLLogL
