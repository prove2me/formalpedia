-- Prove2me | Theorems.hex_f1.hex_4d.Thm_GlobalTheory_TwV_coordRat_toLE_mul
-- name    : GlobalTheory.TwV.coordRat_toLE_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:33:42.166296+00:00
-- url     : https://prove2.me/theorems/f14d315a-fcb3-5506-a05c-f516f50df49a
-- title:
--   Tw V: coord Rat to LE mul
-- statement:
--   The Tw V construction uses the coord Rat to LE mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalChangeIntertwinesRationalIsometries.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalChangeIntertwinesRationalIsometries.lean#L15-L16

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_2a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChangeIntertwinesRationalIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.TwV
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ}

theorem GlobalTheory.TwV.coordRat_toLE_mul (g k : GL (Fin N) E) (v : Fin N → E) : toLE (g * k) v = toLE g (toLE k v) := by sorry
