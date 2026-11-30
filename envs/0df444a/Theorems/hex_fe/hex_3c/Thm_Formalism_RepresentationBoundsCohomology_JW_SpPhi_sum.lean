-- Prove2me | Theorems.hex_fe.hex_3c.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_sum
-- name    : Formalism.RepresentationBoundsCohomology.JW.SpPhi.sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:53:16.600085+00:00
-- url     : https://prove2.me/theorems/fe3cb94a-ff99-4805-b551-647656adc781
-- title:
--   Sp Phi: sum
-- statement:
--   The Sp Phi construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean#L56-L63

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {S : HidaSetting O A} {ι : Type}
  {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {W : NData S ι pr D} {As : Type} [CommRing As] {jS : As →+* (ι → A)} {r : ℕ}

theorem Formalism.RepresentationBoundsCohomology.JW.SpPhi.sum {b : Fin r → ι → D} {κ : Type} (s : Finset κ) (f : κ → ι → D)
    (h : ∀ k ∈ s, SpPhi W jS b (f k)) : SpPhi W jS b (∑ k ∈ s, f k) := by sorry
