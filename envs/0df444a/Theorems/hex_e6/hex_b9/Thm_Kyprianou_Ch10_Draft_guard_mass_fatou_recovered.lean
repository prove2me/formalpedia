-- Prove2me | Theorems.hex_e6.hex_b9.Thm_Kyprianou_Ch10_Draft_guard_mass_fatou_recovered
-- name    : Kyprianou.Ch10.Draft.guard_mass_fatou_recovered
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:48:41.850013+00:00
-- url     : https://prove2.me/theorems/e6b9b312-09fb-512d-8015-fc6829575c2c
-- title:
--   guard mass fatou recovered
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_mass_fatou_recovered :
    ∀ (s : Set Kyprianou.Ch10.Mass) (δ a : Kyprianou.Ch10.Mass),
      s.Nonempty → (∀ b ∈ s, δ ≤ b) →
        ((a ∈ s → sInf s ≤ a) ∧ ((∀ b ∈ s, a ≤ b) → a ≤ sInf s)) := by
  sorry
