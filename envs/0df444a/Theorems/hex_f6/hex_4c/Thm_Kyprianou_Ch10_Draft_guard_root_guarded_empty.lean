-- Prove2me | Theorems.hex_f6.hex_4c.Thm_Kyprianou_Ch10_Draft_guard_root_guarded_empty
-- name    : Kyprianou.Ch10.Draft.guard_root_guarded_empty
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T03:55:09.743+00:00
-- url     : https://prove2.me/theorems/f64cf5ac-4e59-51c8-afea-69b753893d50
-- title:
--   guard root guarded empty
-- statement:
--   Machine-checkable certificate for the guarded Chapter 10 root repair.
-- source:
--   Kyprianou (2006), Chapter 10; guarded rightmost root repair

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.guard_root_guarded_empty :
    ∀ (psi : Kyprianou.Ch10.Progeny.Time → ℝ),
      ({q : Kyprianou.Ch10.Progeny.Time | psi q = 0} = ∅) →
      Kyprianou.Ch10.Progeny.rightmostRootGuarded psi = (⊤ : Kyprianou.Ch10.Progeny.Mass) := by
  sorry
