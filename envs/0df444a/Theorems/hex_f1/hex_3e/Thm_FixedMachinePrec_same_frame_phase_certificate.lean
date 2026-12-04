-- Prove2me | Theorems.hex_f1.hex_3e.Thm_FixedMachinePrec_same_frame_phase_certificate
-- name    : FixedMachinePrec.same_frame_phase_certificate
-- status  : Proved
-- author  : @kj
-- created : 2026-12-04T14:51:55.677385+00:00
-- url     : https://prove2.me/theorems/f13ea714-74f9-560c-9a6c-41b1381a5251
-- title:
--   Counts and exact formula budget along a coherent finite carry phase
-- statement:
--   For at least three machines, start with valid frozen-history recipe groups and a semantic birth-group trace. Follow a finite path of coherent same-frame carry updates, then one further coherent step. If the final child satisfies the actual endpoint geometry—an m-job endpoint inside its parent, high qualifiers reaching that endpoint, and a spare endpoint job—then it has at most m−1 surviving birth groups and at most m exact entries. The exact global union of those entries belongs to the Boolean family with at most 3m leaves. The group count and formula budget are conclusions, not assumed final invariants. This theorem concerns a finite coherent phase under the stated local hypotheses; it does not construct the full recursive hierarchy.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4, paragraphs Birth groups and Exact global forms after the reversal; lemma str:budget, Exact qualifier entries and Exact global qualifier unions. Auxiliary formalization of finite carry phases, not a hierarchy-existence assertion.

import Definitions.hex_05.hex_0f.Def_FixedMachinePrec_RecursiveRecipeCertificates

namespace FixedMachinePrec

theorem same_frame_phase_certificate {N : ℕ} (m : ℕ) (hm : 3 ≤ m)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (W₀ J₀ L Z : Finset (Fin N)) (rootUp : BirthGroupUpset p J₀)
    (initial current next : Finset (Fin N) × List (List (RankedEntryRecipe N)))
    (initialShape : GroupedRecipeShape m initial.2)
    (initialValid : ∀ B ∈ initial.2, ∀ e ∈ B, (recipeFormula e).Valid m)
    (initialSemantic : Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) (initial.1,initial.2.map (recipeBlockSets p rank)))
    (path : Relation.ReflTransGen (CoherentRecipeStep m p rank) initial current)
    (step : CoherentRecipeStep m p rank current next)
    (domain : Z ⊆ current.1) (size : Z.card = m)
    (high : ∀ B ∈ next.2, ∀ x ∈ entryUnion (recipeBlockSets p rank B) ∩ next.1, x ∉ L)
    (reach : ∀ x ∈ next.1 \ L, ∃ y ∈ Z, p x y)
    (spare : ∃ e ∈ Z, ∀ x ∈ current.1 \ L, ¬p x e) :
    next.2.length ≤ m-1 ∧ next.2.flatten.length ≤ m ∧
    (next.2.flatten.map fun e => (recipeFormula e).eval p rank).foldr (· ∪ ·) ∅ ∈
      family p rank m (3*m) := by sorry

end FixedMachinePrec
