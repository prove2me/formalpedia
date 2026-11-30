-- Prove2me | Theorems.hex_e0.hex_fc.Thm_FoundationsML_MultiClass_delta_and_constant_class_vc_dimension_three
-- name    : FoundationsML.MultiClass.delta_and_constant_class_vc_dimension_three
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:52:49.666131+00:00
-- url     : https://prove2.me/theorems/e0fc2234-9e56-4709-bf2d-42d17f4ece0d
-- title:
--   Two-sided delta functions plus constants have VC-dimension 3 (not 2)
-- statement:
--   In Section 5.4 of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, p. 20), the base classifiers are **delta functions**, which predict $+1$ on a single point and $-1$ elsewhere, "or vice versa ($-1$ on one point and $+1$ elsewhere)", together with the two constant functions $\pm1$. The paper asserts that "the VC-dimension of this class of functions is exactly 2". The correct value is $3$.
--
--   **Statement.** Let $X$ be a set containing three distinct points $p,q,r$. Let $\mathcal H$ be the class of Boolean functions on $X$ consisting of
--
--   1. the constant functions $\mathrm{true}$ and $\mathrm{false}$;
--   2. the positive deltas $\delta^+_a(x)=\mathbf 1[x=a]$, $a\in X$;
--   3. the negative deltas $\delta^-_a(x)=\mathbf 1[x\ne a]$, $a\in X$.
--
--   Then
--   $$
--   \operatorname{VCdim}(\mathcal H)=3 .
--   $$
--
--   The three points $p,q,r$ are shattered: every labeling of three points has at most one point in the minority, and is realized by a constant, a positive delta or a negative delta. No four points are shattered, since on any $m$ points $\mathcal H$ realizes at most $2+2m<2^m$ labelings once $m\ge4$. With one-sided deltas only (items 1–2), the VC-dimension would be $2$, as stated in the paper. The paper's conclusion, that each base rule is very simple while their averages fit any sample, is unaffected.
--
--   **Formalization Note.** The VC-dimension is the platform's `HasVCDim`: the growth function equals $2^3$ at $3$, and $\Pi_{\mathcal H}(m)=2^m$ forces $m\le3$. Labels are Boolean, with $\mathrm{true}$ standing for $+1$.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Section 5.4 'Why averaging can increase complexity', p. 20 (the class of delta functions predicting +1 on a single point and -1 elsewhere 'or vice versa', together with the two constant functions; the paper states 'the VC-dimension of this class of functions is exactly 2')

import Mathlib
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim

namespace FoundationsML.MultiClass

open FoundationsML.RademacherVC in
theorem delta_and_constant_class_vc_dimension_three {X : Type*} [DecidableEq X] (p q r : X) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    HasVCDim ({fun _ => true, fun _ => false} ∪ Set.range (fun a : X => fun x => decide (x = a)) ∪
      Set.range (fun a : X => fun x => !decide (x = a))) 3 := by sorry

end FoundationsML.MultiClass
