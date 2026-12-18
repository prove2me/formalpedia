-- Prove2me | Theorems.hex_fe.hex_79.Thm_MixedTomoReduction_lemma_5_4
-- name    : MixedTomoReduction.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:18.869946+00:00
-- url     : https://prove2.me/theorems/fe79e13c-7519-5933-aa3f-5791dd3d9f91
-- title:
--   Helper lemma: $d[n](d+n)^{\uparrow k}\int|u\rangle\langle u|^{\otimes(n+k)}du=(e+X_{n+k})\cdots(e+X_{n+1})(\Pi^n_{\mathrm{sym}}\otimes I^{\otimes k})$
-- statement:
--   Let $n\ge1$, $d\ge2$ and $k\ge1$. Then
--   $$d[n]\cdot(d+n)^{\uparrow k}\cdot\int|u\rangle\langle u|^{\otimes(n+k)}\,du=(e+X_{n+k})\cdots(e+X_{n+1})\cdot\big(\Pi^n_{\mathrm{sym}}\otimes I^{\otimes k}\big),$$
--   where $a^{\uparrow b}=a(a+1)\cdots(a+b-1)$ is the rising factorial and $du$ is the uniform measure on unit vectors of $\mathbb C^d$.
--
--   It converts every Haar moment of the GPS estimator into a group-algebra expression.
--
--   **Formalization Note** $(d+n)^{\uparrow k}$ is `Nat.ascFactorial (d + n) k`.
--
--   Differences from the source: none.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 31, Lemma 5.4

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 5.4 (p. 31): `d[n] (d+n)^{↑k} ∫ |u⟩⟨u|^{⊗(n+k)} du =
(e + X_{n+k}) ⋯ (e + X_{n+1}) (Π^n_sym ⊗ I^{⊗k})`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_5_4 (d n k : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ((symDim (Fin d) n : ℂ) * ((d + n).ascFactorial k : ℂ)) •
        opIntegral (uniformPure (Fin d)) (fun u => tensorPower (n + k) (pure u)) =
      permAction (jmUpper n k) *
        tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) k)) := by sorry

end MixedTomoReduction
