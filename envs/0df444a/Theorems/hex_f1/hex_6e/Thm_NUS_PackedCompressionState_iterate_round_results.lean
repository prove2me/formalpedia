-- Prove2me | Theorems.hex_f1.hex_6e.Thm_NUS_PackedCompressionState_iterate_round_results
-- name    : NUS.PackedCompressionState.iterate_round_results
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:41.299766+00:00
-- url     : https://prove2.me/theorems/f16e8294-577c-5306-857f-6046429de560
-- title:
--   Packed Compression State: iterate round results
-- statement:
--   Iterate the verified round interface two rounds at a time.  Two successive
--   `2/3` contractions at least halve the live count, giving the logarithmic round bound;
--   the geometric square-root sum is bounded by `12√m`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3872-L4001
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3872-L4001

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
open NUS.PackedCompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}

theorem NUS.PackedCompressionState.iterate_round_results (D₀ : ℝ) (hD₀ : 0 < D₀) (L mstar : ℕ)
    (hmstar16 : 16 ≤ mstar)
    (hstep : ∀ (X : PackedCompressionState S P) (M : ℤ),
      X.st.CoreBound M → 1 ≤ M →
      (∀ v, (X.st.blocks.block v).card < L) →
      mstar ≤ X.liveCard → Nonempty (RoundResult X M L D₀))
    (X : PackedCompressionState S P) (M : ℤ) (hM : X.st.CoreBound M)
    (hM1 : 1 ≤ M) (hlight : ∀ v, (X.st.blocks.block v).card < L) :
    Nonempty (IterationResult X M L mstar D₀) := by sorry
