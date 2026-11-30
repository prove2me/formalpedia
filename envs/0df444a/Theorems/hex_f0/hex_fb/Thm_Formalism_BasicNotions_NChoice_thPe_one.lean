-- Prove2me | Theorems.hex_f0.hex_fb.Thm_Formalism_BasicNotions_NChoice_thPe_one
-- name    : Formalism.BasicNotions.NChoice.thPe_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:30:33.266468+00:00
-- url     : https://prove2.me/theorems/f0fbffdd-a292-5252-b224-2dae7435eca2
-- title:
--   NChoice: th Pe one
-- statement:
--   The NChoice construction uses the th Pe one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataIdx.lean#L258-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataIdx.lean#L258-L271

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.BasicNotions.NChoice.thPe_one (D : D7) (c : NChoice D) (w : D.what₂.places.Pl) (j : ℕ)
    (m : D.nexp.MtV (c.twI w) j (c.sd w) (c.k' w) (c.Q w) ((c.psi' w).comp (D.ntw.art (c.twI w) (c.Q w)))) :
    NChoice.thPe D c w j ((1 : FractionRing (c.Oe w)) ⊗ₜ m) =
      ((Algebra.linearMap (D.ntw.Ok (c.twI w) (c.k' w)) (FractionRing (c.Oe w))).restrictScalars (D.ntw.O (c.twI w))).rTensor
        (D.nexp.Fm (c.twI w) j (c.sd w))
        (D.nexp.thP (c.twI w) j (c.sd w) (c.k' w) (c.Q w) ((c.psi' w).comp (D.ntw.art (c.twI w) (c.Q w))) m) := by sorry
