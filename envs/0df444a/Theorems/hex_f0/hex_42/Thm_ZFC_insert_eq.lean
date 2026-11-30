-- Prove2me | Theorems.hex_f0.hex_42.Thm_ZFC_insert_eq
-- name    : ZFC.insert_eq
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T16:28:05.804926+00:00
-- url     : https://prove2.me/theorems/f042a5bc-61a5-5980-8467-e0ac8e2fad84
-- title:
--   Insertion is union with a singleton
-- statement:
--   Inserting $x$ into $y$ is the same as taking the union of $y$ with the singleton $\{x\}$: $\mathrm{insert}\ x\ y = \{x\} \cup y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L550

import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega
import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem insert_eq (x y : ZFC) : insert x y = {x} ∪ y := by sorry

end ZFC
