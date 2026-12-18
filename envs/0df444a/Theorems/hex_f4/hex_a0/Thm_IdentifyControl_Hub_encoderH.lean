-- Prove2me | Theorems.hex_f4.hex_a0.Thm_IdentifyControl_Hub_encoderH
-- name    : IdentifyControl.Hub.encoderH
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:11:27.421024+00:00
-- url     : https://prove2.me/theorems/f4a07bbc-e9bf-531f-9b37-9d331e3ca466
-- title:
--   The hub gadget is computable in polynomial time
-- statement:
--   The construction of the hub gadget is a polynomial-time reduction.
--
--   For every fixed number $N$ of blocks there is a polynomial-time computable map $G$ that, given the code of a Set Cover instance $I$ with $n$ points, outputs the code
--
--   $$
--   G(\langle I\rangle) = \langle (D_{N,I}, s, t) \rangle
--   $$
--
--   of the hub gadget digraph $D_{N,I}$ with $L = Nn$ copies, together with its source and sink.
--
--   This is the first half of the corrected reduction in the proof of Theorem 4.4.
--
--   **Formalization Note** Polynomial time is `CookPvsNP.PolyTimeComputable`; the input code is `SCInstance.encode` and the output is `STInst.enc` of `hubInst N I` (node and arc numbers in binary).
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12), construction of the digraph (variant: IdentifyControl_HubGadget)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_96.hex_b9.Def_IdentifyControl_HubGadget

set_option autoImplicit false

namespace IdentifyControl.Hub

open SetCoverThreshold.SetCover

theorem encoderH (N : ℕ) : ∃ G : List (Option Bool) → List Sym, CookPvsNP.PolyTimeComputable G ∧
    ∀ I : SCInstance, G I.encode = (hubInst N I).enc := by sorry

end IdentifyControl.Hub
