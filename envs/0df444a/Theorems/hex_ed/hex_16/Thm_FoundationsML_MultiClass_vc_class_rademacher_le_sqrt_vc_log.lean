-- Prove2me | Theorems.hex_ed.hex_16.Thm_FoundationsML_MultiClass_vc_class_rademacher_le_sqrt_vc_log
-- name    : FoundationsML.MultiClass.vc_class_rademacher_le_sqrt_vc_log
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:18.788283+00:00
-- url     : https://prove2.me/theorems/ed167052-7f28-5237-bf20-256019b7fad7
-- title:
--   $\widehat{\mathfrak R}_S(H)\le\sqrt{2\,\mathrm{VCdim}(H)\log(m+1)/m}$ for a binary class $H$ (the bound behind DeepBoost Eq. (9))
-- statement:
--   This is the VC-dimension bound on the Rademacher complexity that Cortes, Mohri and Syed (*Deep Boosting*, ICML 2014, Section 4) invoke to derive their estimate (9) for decision trees: $\mathfrak R_m(H)\le\sqrt{2\,\mathrm{VCdim}(H)\log(m+1)/m}$ for any binary hypothesis class $H$.
--
--   **Setting.** Let $H$ be a nonempty class of functions $X\to\{\text{false},\text{true}\}$ with VC-dimension $D$, in the sense of Definition 3.10 of Mohri, Rostamizadeh and Talwalkar: $\Pi_H(D)=2^D$, and $\Pi_H(n)=2^n$ implies $n\le D$. Identify each $h\in H$ with the $\{\pm1\}$-valued function $x\mapsto+1$ if $h(x)$ is true and $-1$ otherwise. Let $S=(x_1,\dots,x_m)$, $m\ge1$, be a sample, and let $\widehat{\mathfrak R}_S$ be the empirical Rademacher complexity.
--
--   **Statement.**
--   $$
--   \widehat{\mathfrak R}_S(H)\le\sqrt{\frac{2D\log(m+1)}{m}} .
--   $$
--   Since the bound holds for every sample, it also bounds $\mathfrak R_m(H)$. With $\mathrm{VCdim}(T_n)\le(2n+1)\log_2(d+2)$ for decision trees with $n$ nodes in dimension $d$, it yields the paper's estimate (9), $\mathfrak R_m(T_n)\le\sqrt{(4n+2)\log_2(d+2)\log(m+1)/m}$.
--
--   **Formalization Note.** VC-dimension and growth function are `HasVCDim` and `GrowthFunction` from `Definitions.Def_FoundationsML_RademacherVC_*`. The empirical Rademacher complexity is `EmpiricalRademacherComplexity` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2`, applied to the $\pm1$-valued class.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 4, 'Since R_m(H) <= sqrt(2 VC-dim(H) log(m+1)/m), for any hypothesis class H we have ... (9)'; via Massart's lemma and Sauer's lemma, Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Theorems 3.7 and 3.17

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass FoundationsML.RademacherVC

open Finset in
theorem vc_class_rademacher_le_sqrt_vc_log {X : Type*} {m D : ℕ} (hm : 0 < m) (H : Set (X → Bool)) (hHne : H.Nonempty)
    (hVC : HasVCDim H D) (S : Fin m → X) :
    EmpiricalRademacherComplexity
      {g : X → ℝ | ∃ h ∈ H, g = fun x => if h x then (1 : ℝ) else -1} S ≤
      Real.sqrt (2 * D * Real.log (m + 1) / m) := by sorry

end FoundationsML.MultiClass
