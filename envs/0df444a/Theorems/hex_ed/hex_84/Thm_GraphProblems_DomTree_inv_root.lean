-- Prove2me | Theorems.hex_ed.hex_84.Thm_GraphProblems_DomTree_inv_root
-- name    : GraphProblems.DomTree.inv_root
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:03:19.570139+00:00
-- url     : https://prove2.me/theorems/ed8493aa-7019-4708-bb78-8c752380c660
-- title:
--   Dom Tree: inv root
-- statement:
--   The Dom Tree construction uses the inv root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/DomTree.lean#L150-L158
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/DomTree.lean#L150-L158

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b8.hex_19.Def_GraphProblems_Interfaces
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_98.hex_ea.Def_GraphProblems_DomTree
set_option autoImplicit false
section
open GraphProblems GraphProblems.DomTree
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat Finset
variable {n : ℕ} {a : Fin n → Bool}

theorem GraphProblems.DomTree.inv_root (n s w : ℕ) (m : List Bool) : Inv n s w (rootD (List.replicate n (), s, m)) 0 0 := by sorry
