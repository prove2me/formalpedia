-- Prove2me | Theorems.hex_ef.hex_a0.Thm_FD1D_V5_Transport_iterate_lawInvariant_of_swapInvariant
-- name    : FD1D.V5.Transport.iterate_lawInvariant_of_swapInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:28:29.250345+00:00
-- url     : https://prove2.me/theorems/efa04ba6-19d9-540f-9e60-46c6156e6de5
-- title:
--   Transport: iterate law Invariant of swap Invariant
-- statement:
--   The Transport construction uses the iterate law Invariant of swap Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L419-L433
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L419-L433

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.iterate_lawInvariant_of_swapInvariant
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (FD1D.TreeSymmetry.inventorySwap d.isLt v))
    (n : ℕ) :
    ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant
        ((Dynamics.kernel a ha hm).iterate n μ)
        (FD1D.TreeSymmetry.inventorySwap d.isLt v) := by sorry
