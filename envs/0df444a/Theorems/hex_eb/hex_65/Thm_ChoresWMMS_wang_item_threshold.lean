-- Prove2me | Theorems.hex_eb.hex_65.Thm_ChoresWMMS_wang_item_threshold
-- name    : ChoresWMMS.wang_item_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:04:08.524034+00:00
-- url     : https://prove2.me/theorems/eb65e3ef-f117-5cb2-8289-904452ccc3a1
-- title:
--   Items after index $\sum_{j\le i}\lfloor w_j/w_{i+1}\rfloor$ cost at most $\mathrm{WMMS}$
-- statement:
--   This is the item-threshold fact quoted in the technical overview (Section 2.2, p. 6): "Wang et al. [35] proved that, for all $1\le i<n$, each item after the index $\lfloor\frac{w_1}{w_{i+1}}\rfloor+\dots+\lfloor\frac{w_i}{w_{i+1}}\rfloor$ has value no more than $\mathrm{WMMS}_i$ for agent $a_i$."
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and nonnegative costs.
--
--   1. **General form.** Let $a_i$ be an agent whose costs are IDO, $v_i(e_1)\ge\dots\ge v_i(e_m)$. Every item $e_h$ with
--   $$h>\sum_{j:\,w_j>w_i}\Big\lfloor\frac{w_j}{w_i}\Big\rfloor$$
--   satisfies $v_i(e_h)\le\mathrm{WMMS}_i$.
--   2. **Indexed form.** Suppose the weights are sorted, $w_1\ge w_2\ge\dots\ge w_n$, let $1\le i<n$, and suppose agents $a_i$ and $a_{i+1}$ have IDO costs. Every item $e_h$ with
--   $$h>\Big\lfloor\frac{w_1}{w_{i+1}}\Big\rfloor+\dots+\Big\lfloor\frac{w_i}{w_{i+1}}\Big\rfloor$$
--   satisfies both $v_i(e_h)\le\mathrm{WMMS}_i$, as quoted, and $v_{i+1}(e_h)\le\mathrm{WMMS}_{i+1}$.
--
--   This threshold is what the earlier $O(\log n)$ algorithm uses to decide from which item on agent $a_i$ may receive items. The present paper's Claim 1 is the analogue for canonical instances.
--
--   **Formalization Note** Agents are `Fin n` (0-based), so the paper's $a_i$ and $a_{i+1}$ are `k` and `⟨k+1, hk⟩`, and the paper's $j=1,\dots,i$ are the indices `j.val ≤ k.val`. Items are 0-based and $h$ is `e.val + 1`. $\lfloor\cdot\rfloor$ is `Nat.floor`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.2 (Technical Overview), p. 6: 'Wang et al. [35] proved that, for all 1 <= i < n, each item after the index floor(w_1/w_{i+1}) + ... + floor(w_i/w_{i+1}) has value no more than WMMS_i for agent a_i.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wang_item_threshold {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hV : I.Valid) :
    (∀ (i : Fin n), Antitone (I.v i) → ∀ e : Fin m,
      ∑ j ∈ univ.filter (fun j => I.w i < I.w j), ⌊I.w j / I.w i⌋₊ < e.val + 1 →
      I.v i e ≤ WMMS I i) ∧
    (Antitone I.w → ∀ (k : Fin n) (hk : k.val + 1 < n), Antitone (I.v k) →
      Antitone (I.v ⟨k.val + 1, hk⟩) → ∀ e : Fin m,
      ∑ j ∈ univ.filter (fun j : Fin n => j.val ≤ k.val),
          ⌊I.w j / I.w ⟨k.val + 1, hk⟩⌋₊ < e.val + 1 →
      I.v k e ≤ WMMS I k ∧ I.v ⟨k.val + 1, hk⟩ e ≤ WMMS I ⟨k.val + 1, hk⟩) := by sorry

end ChoresWMMS
