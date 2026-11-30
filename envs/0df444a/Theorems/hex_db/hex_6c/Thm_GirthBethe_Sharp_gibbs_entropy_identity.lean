-- Prove2me | Theorems.hex_db.hex_6c.Thm_GirthBethe_Sharp_gibbs_entropy_identity
-- name    : GirthBethe.Sharp.gibbs_entropy_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:24:30.294739+00:00
-- url     : https://prove2.me/theorems/db6c6cc1-94e1-52a9-95df-c521a10eea5f
-- title:
--   Entropy of a Gibbs measure
-- statement:
--   Let $\Omega$ be a finite set and $w:\Omega\to[0,\infty)$ a weight function with total mass $Z=\sum_{y\in\Omega}w(y)>0$. Let $\mu(x)=w(x)/Z$ be the associated probability distribution. Then its Shannon entropy satisfies
--
--   $$H(\mu)=-\sum_{x}\mu(x)\log\mu(x)=\log Z-\sum_{x\in\Omega}\mu(x)\log w(x).$$
--
--   In the proof of Theorem 1.3, $\Omega$ is the set of perfect matchings $M$ of $G_A$, $w(M)=\prod_{e\in M}A_e$ and $Z=\mathrm{per}(A)$. Since $\log w(M)=\sum_{e\in M}\log A_e$, the identity becomes $H(\mu_A)=\log\mathrm{per}(A)-\sum_e p_e\log A_e$. Combined with Theorem 3.1, this turns the entropy bound into the permanent upper bound.
--
--   **Formalization Note** Logarithms use the convention $\log 0=0$, so zero-weight points contribute nothing to either side.
-- source:
--   Jain–Dong, Optimal girth-dependent bounds for the Bethe approximation of the permanent (STOC 2027 submission #705), §3, proof of Theorem 1.3 from Theorem 3.1, p. 9: 'H(μ) = −E_{M∼μ} log μ(M) = log per(A) − ∑_e p_e log A_e'.

import Mathlib
import Definitions.hex_a3.hex_20.Def_FuchsThesis_Types_entropy

open Finset

namespace GirthBethe.Sharp

/-- Entropy of a Gibbs measure `μ(x) = w(x)/Z`: `H(μ) = log Z - ∑ₓ μ(x) log w(x)`
(the identity `H(μ_A) = log per(A) - ∑ p_e log A_e` in the proof of Theorem 1.3). -/
theorem gibbs_entropy_identity {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hZ : 0 < ∑ y, w y) :
    FuchsThesis.Types.entropy (fun x => w x / ∑ y, w y) =
      Real.log (∑ y, w y) - ∑ x, (w x / ∑ y, w y) * Real.log (w x) := by sorry

end GirthBethe.Sharp
