-- Prove2me | Theorems.hex_fb.hex_b1.Thm_SymmetricDesignLeviSNFCore_t03_pg_kirchhoff_diff
-- name    : SymmetricDesignLeviSNFCore.t03_pg_kirchhoff_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:44:25.302897+00:00
-- url     : https://prove2.me/theorems/fbb1c432-3be0-5765-b5b9-75c521b1be60
-- title:
--   T03 pg kirchhoff diff (ARR-2026-5Y98B8VHFF8QCAZT)
-- statement:
--   Formalized theorem `SymmetricDesignLeviSNFCore.t03_pg_kirchhoff_diff` from **Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical Groups, and Biplane Separation** (`ARR-2026-5Y98B8VHFF8QCAZT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Y98B8VHFF8QCAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical ", AIRR.SCIENCE record ARR-2026-5Y98B8VHFF8QCAZT, https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L24-L28

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem SymmetricDesignLeviSNFCore.t03_pg_kirchhoff_diff (q : Nat) :
    pgDeg q * pgDeg q - q = pgOrder q := by sorry
