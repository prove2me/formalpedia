-- Prove2me | Theorems.hex_f2.hex_5b.Thm_Auto_jump_estimates_imply_variation_enorm
-- name    : Auto.jump_estimates_imply_variation_enorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:42.605516+00:00
-- url     : https://prove2.me/theorems/f25b748a-31d2-5236-b1f6-5368ff470ab0
-- title:
--   Auto: jump estimates imply variation enorm
-- statement:
--   **Lemma (From jump estimates to variation).**
--
--   Let $B$ be a seminormed space, let $a:\mathbb{N}\to B$, let $r_0\ge2$, and let $D>0$. Assume that,
--   for every $J\ge1$ and every $0<N_0<\cdots<N_J$,
--
--   $$
--   \sum_{j\in[J)}\|a(N_{j+1})-a(N_j)\|^2\le D J^{1-2/r_0}.
--   $$
--
--   If $r>r_0$, then
--
--   $$
--   \|a\|_{V_r(N\in\mathbb{N},\ N\ge1;B)}
--   \le 2^{1-1/r_0}\left(\tfrac{r}{r-r_0}\right)^{1/r}D^{1/2}.
--   $$
--
--   If $r_0=2$, then
--
--   $$
--   \|a\|_{V_2(N\in\mathbb{N},\ N\ge1;B)}\le D^{1/2}.
--   $$
--
--   See also `Auto.jump_estimates_imply_variation_endpoint_enorm`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1225-L1234
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1225-L1234

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.jump_estimates_imply_variation_enorm {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) {r0 D r : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D) (hr : r0 < r)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal D * ENNReal.ofReal ((L : ℝ) ^ (1 - 2 / r0))) :
    naturalVariationSeminorm a r ≤ ENNReal.ofReal
      (2 ^ (1 - 1 / r0) * (r / (r - r0)) ^ (1 / r) * √D) := by sorry
