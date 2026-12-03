-- Prove2me | Theorems.hex_eb.hex_63.Thm_MindUploadIdentification_stratified_assignment_margin_iff_single_cycles
-- name    : MindUploadIdentification.stratified_assignment_margin_iff_single_cycles
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T04:39:55.648026+00:00
-- url     : https://prove2.me/theorems/eb637a17-9003-506f-812c-5e9427eaa2b4
-- title:
--   Single-cycle certificate for robust within-stratum identification
-- statement:
--   Let $S_{ij}$ be a complete identification-score matrix and label each target by its stratum. A permutation $\pi$ is admissible when the stratum of $\pi(j)$ is that of $j$ for every target $j$. For a nonnegative entry-error allowance $\varepsilon$, define the adjusted gap against $\pi$ by
--   $$G(\pi)=\sum_{j:\pi(j)\ne j}\big(S_{jj}-S_{\pi(j),j}-2\varepsilon\big).$$
--
--   Prove that $G(\pi)>0$ for every admissible nonidentity permutation if and only if it holds for every admissible permutation consisting of a single nontrivial cycle with all other targets fixed. Thus the complete score matrix can be tested cycle by cycle rather than by considering permutations with multiple disjoint cycles. This reduction does not say that cycles of length two suffice. For example, using the rows $(0,1,-2)$, $(-2,0,1)$ and $(1,-2,0)$ in one stratum at $\varepsilon=0$, all swaps score less than the identity, but one three-cycle scores higher.
--
--   An adjusted gap controls sensitivity to the indicated bounded score errors, not statistical power or validity of the exchangeability assumption.
-- source:
--   mind-upload.com validation protocol, Step 6 on restricting individual assignments to strata and counting ties, https://mind-upload.com/validation.html#protocol ; adjusted-margin predecessor, https://prove2.me/theorems/71d1a5ff-2c91-5689-88ba-593ab19edb0d ; established assignment stability perspective: Friedlander (2026), §2.2, https://arxiv.org/html/2611.01584v1 . The cycle criterion is an application to the protocol, rather than a quotation of a theorem from the site.

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace MindUploadIdentification
theorem stratified_assignment_margin_iff_single_cycles
    (n : Nat) (stratum : Fin n → Nat) (S : Fin n → Fin n → ℝ) (ε : ℝ) :
    let preserves : Equiv.Perm (Fin n) → Prop := fun π => ∀ j, stratum (π j) = stratum j
    let gap : Equiv.Perm (Fin n) → ℝ := fun π =>
      ∑ j, if π j = j then 0 else S j j - S (π j) j - 2 * ε
    (∀ π, preserves π → π ≠ 1 → 0 < gap π) ↔
      (∀ π, preserves π → π.IsCycle → 0 < gap π) := by sorry
end MindUploadIdentification
