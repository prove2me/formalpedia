-- Prove2me | Theorems.hex_fe.hex_0d.Thm_SensitivityBlockPacking_symmetric_two_copy
-- name    : SensitivityBlockPacking.symmetric_two_copy
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-27T21:16:39.277726+00:00
-- url     : https://prove2.me/theorems/fe0d0aca-42d2-41eb-997d-fbbd1869ad9d
-- title:
--   Combining two sensitive-block packings in both orientations
-- statement:
--   Let $f$ and $g$ be Boolean functions on the same finite coordinate set. Both vanish at the all-zero input. Suppose $f$ has an indexed family of $L$ nonempty sensitive blocks there and $g$ has an indexed family of $H$ such blocks. In each family every coordinate occurs at most $D$ times. Repeated blocks are allowed.
--
--   On two disjoint copies of the coordinates, define $F(x,y)=(f(x)\land g(y))\lor(g(x)\land f(y))$. Then $F$ has an indexed family of $2LH$ nonempty sensitive blocks at zero, with every coordinate used at most $D(L+H)$ times.
-- source:
--   Original counting argument for rank-dependent block packings, developed for the Prove2Me Reach 2.15 mission. The Boolean flip is OAI.Paper320.flip from the campaign foundation. https://prove2.me/theorems/d9f3f773-9b62-4684-8705-7695ad1882d7

import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Mathlib
open scoped Classical

theorem SensitivityBlockPacking.symmetric_two_copy {I : Type} [Fintype I] (L H D : ℕ)
    (low high : (I → Bool) → Bool) (p : Fin L → Finset I) (q : Fin H → Finset I)
    (zlow : low (fun _ => false) = false) (zhigh : high (fun _ => false) = false)
    (pn : ∀ a, (p a).Nonempty) (qn : ∀ a, (q a).Nonempty)
    (pon : ∀ a, low (OAI.Paper320.flip (fun _ => false) (p a)) = true)
    (qon : ∀ a, high (OAI.Paper320.flip (fun _ => false) (q a)) = true)
    (pc : ∀ i, ((Finset.univ : Finset (Fin L)).filter (fun a => i ∈ p a)).card ≤ D)
    (qc : ∀ i, ((Finset.univ : Finset (Fin H)).filter (fun a => i ∈ q a)).card ≤ D) :
    let gate : (Bool × I → Bool) → Bool := fun x =>
      (low (fun i => x (false,i)) && high (fun i => x (true,i))) ||
      (high (fun i => x (false,i)) && low (fun i => x (true,i)))
    ∃ U : Fin (2*(L*H)) → Finset (Bool × I),
      (∀ a, (U a).Nonempty) ∧
      (∀ a, gate (OAI.Paper320.flip (fun _ => false) (U a)) ≠ gate (fun _ => false)) ∧
      ∀ i, ((Finset.univ : Finset (Fin (2*(L*H)))).filter (fun a => i ∈ U a)).card ≤ D*(L+H) := by sorry
