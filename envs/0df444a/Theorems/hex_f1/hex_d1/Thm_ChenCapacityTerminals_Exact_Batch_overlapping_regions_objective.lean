-- Prove2me | Theorems.hex_f1.hex_d1.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_objective
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_regions_objective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:30.869778+00:00
-- url     : https://prove2.me/theorems/f1d1e38b-7fad-5bad-b370-4079ccf3e261
-- title:
--   Figure 1 objective: $f(Y)=11|Y|$ without $x$, $f(Y)=1+|Y\setminus\{x\}|$ with $x$; each selected terminal nets $-4$
-- statement:
--   This is the argument the source gives for the "Overlapping regions" example of Section 3 (Figure 1): "To see this, including $x$ makes each selected terminal cost one and earn five, while adding an unselected terminal costs one. Excluding $x$ gives objective at least zero."
--
--   Let $G$ be the Figure 1 network: root $q=0$, terminals $1,2,3,4$, nontarget $x=5$, with
--   - $q\to x$ and $q\to i$ of capacity one;
--   - $x\to i$ of capacity ten.
--
--   Let $f$ be its cut function. Then, for every rooted sink side $Y$ (nonempty, avoiding $q$):
--   1. if $x\notin Y$, every terminal of $Y$ receives $1+10$, so
--   $$
--   f(Y)=11\,|Y| ;
--   $$
--   2. if $x\in Y$, the side pays one for $x$ and one for each terminal it contains:
--   $$
--   f(Y)=1+|Y\setminus\{x\}| ;
--   $$
--   3. consequently, for any group $J\subseteq\{1,2,3,4\}$ and $U=5$:
--      - if $x\notin Y$, then $f(Y)-5|J\cap Y|\ge0$;
--      - if $x\in Y$, then
--   $$
--   f(Y)-5\,|J\cap Y|=1+|(Y\setminus\{x\})\setminus J|-4\,|J\cap Y| .
--   $$
--
--   So each selected terminal contributes $1-5=-4$, each unselected terminal $+1$, and $x$ itself $+1$. The objective is therefore minimized exactly by $\{x\}\cup J$.
--
--   **Formalization Note.** $G$ is the complete arc-record network of the example's capacity matrix, as in `ChenCapacityTerminals.Exact.Batch.overlapping_regions_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, 'Overlapping regions' (pp. 7-8): 'including x makes each selected terminal cost one and earn five, while adding an unselected terminal costs one. Excluding x gives objective at least zero.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_regions_objective :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- excluding x, every terminal of a rooted side pays 1 + 10 = 11 ...
    (∀ Y, RootSide G 0 Y → 5 ∉ Y → cut G Y = 11 * Y.card) ∧
    -- ... including x, the side pays one for x and one for each terminal it contains ...
    (∀ Y, RootSide G 0 Y → 5 ∈ Y → cut G Y = 1 + (Y.erase 5).card) ∧
    -- ... so for any terminal group J and U = 5, excluding x gives objective at least zero,
    -- while including x each selected terminal costs one and earns five
    (∀ J ⊆ ({1, 2, 3, 4} : Finset ℕ), ∀ Y, RootSide G 0 Y →
      (5 ∉ Y → 0 ≤ cut G Y - 5 * ((J ∩ Y).card : ℝ)) ∧
      (5 ∈ Y → cut G Y - 5 * ((J ∩ Y).card : ℝ) =
        1 + (((Y.erase 5) \ J).card : ℝ) - 4 * ((J ∩ Y).card : ℝ))) := by sorry

end ChenCapacityTerminals.Exact.Batch
