-- Prove2me | Theorems.hex_e0.hex_15.Thm_APFB06_occupant_subfamily_cost
-- name    : APFB06.occupant_subfamily_cost
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-13T17:17:06.802855+00:00
-- url     : https://prove2.me/theorems/e015401d-6876-4054-9920-50e2879f9e9d
-- title:
--   B06 bounds each occupied subfamily when joint service restricts
-- statement:
--   B06 supplies an actual joint alignment whose entire nonempty carried family has infimal joint cost at most the context capacity. Assume that each protocol in the joint class of a family also belongs to the joint class of each subfamily. Then every subfamily of that same alignment has infimal joint cost at most the capacity and hence finite. The infimum uses the original protocols, whole resources and calibration. Under the author’s November 13 reading, the original joint class consists exactly of the admitted protocols that serve every family member from their own maintained, sufficient and actually used records. On those same data, a protocol serving the whole family serves each subfamily.
-- source:
--   Theorems/Thm_APFB06_occupant_subfamily_cost.lean, declaration at line 22 (Sib v15; source-scoped review). FOUNDATION_INPUTS revision 2026-10-04.1, B06; November 12 continuation and eight-decisions rulings, with each extra premise retained.

import Definitions.hex_67.hex_b0.Def_APF_B06_DeclaredInput
import Mathlib.Data.ENNReal.Basic

set_option autoImplicit false

theorem APFB06.occupant_subfamily_cost
    {Context : Type*} {Raw FullProcess Resource : Context → Type*}
    (Cont : (g : Context) → Raw g → FullProcess g → Prop)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont g) → Bool))
    (protocols : (g : Context) → Set (FullProcess g))
    (J : (g : Context) → Finset (APFB06.Task (Cont g) (D g)) → Set {p // p ∈ protocols g})
    (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
    (calibration : (g : Context) → Resource g → NNReal)
    (C : Context → NNReal)
    (actualJoint : Set (Sigma fun g => APFB06.OriginalAlignment (Cont g) (D g)))
    (hB06 : APFB06.AmendedB06_20260914 Cont D protocols J wholeResource calibration C actualJoint)
    (hJ : ∀ (g : Context) (S S' : Finset (APFB06.Task (Cont g) (D g))),
      S' ⊆ S → J g S ⊆ J g S') :
    ∃ o : Sigma fun g => APFB06.OriginalAlignment (Cont g) (D g),
      o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
      ∀ S' : Finset (APFB06.Task (Cont o.1) (D o.1)), S' ⊆ o.2.carried →
        APFB06.originalCost (J o.1) (wholeResource o.1) (calibration o.1) S' ≤ (C o.1 : ENNReal) ∧
        APFB06.originalCost (J o.1) (wholeResource o.1) (calibration o.1) S' ≠ ⊤ := by sorry
