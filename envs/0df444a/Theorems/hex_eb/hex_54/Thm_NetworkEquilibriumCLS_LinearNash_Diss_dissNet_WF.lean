-- Prove2me | Theorems.hex_eb.hex_54.Thm_NetworkEquilibriumCLS_LinearNash_Diss_dissNet_WF
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.dissNet_WF
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:12.460064+00:00
-- url     : https://prove2.me/theorems/eb542358-b6f6-4687-813f-fd93ba4c0e4c
-- title:
--   The network $G_C$ of Theorem 4.4.2 is well formed
-- statement:
--   For every well-formed normal-form NOR circuit $D$ (`NorCkt.WF`), the biased network $G_C=$ `dissNet D` of the proof of Theorem 4.4.2 is well formed (`BNet.WF`):
--
--   1. it has at least two core vertices ($T$ and $F$);
--   2. every core edge joins two distinct core vertices;
--   3. every bias gadget of Types 8–15 reads core vertices other than $T$, its NOR gates read only earlier wires, and its outputs bias core vertices other than $T$ and $F$.
--
--   This is the bookkeeping fact that makes the generic compilation theorem applicable to $G_C$.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2, construction of $G_C$ (Types 1–15, printed pp.98–106)

import Mathlib
import Definitions.hex_e1.hex_1e.Def_NetworkEquilibriumCLS_LinearNash_DissNet

theorem NetworkEquilibriumCLS.LinearNash.Diss.dissNet_WF (D : NetworkEquilibriumCLS.LinearNash.NorCkt) (hW : D.WF) :
    (NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).WF := by sorry
