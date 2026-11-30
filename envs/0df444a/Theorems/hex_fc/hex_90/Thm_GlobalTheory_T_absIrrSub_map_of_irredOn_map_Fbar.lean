-- Prove2me | Theorems.hex_fc.hex_90.Thm_GlobalTheory_T_absIrrSub_map_of_irredOn_map_Fbar
-- name    : GlobalTheory.T.absIrrSub_map_of_irredOn_map_Fbar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:16:11.203247+00:00
-- url     : https://prove2.me/theorems/fc9073d3-95c1-5a75-be9e-3260d2984327
-- title:
--   T: abs Irr Sub map of irred On map Fbar
-- statement:
--   The T construction uses the abs Irr Sub map of irred On map Fbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrrTransferAbsIrrStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrrTransferAbsIrrStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrrTransferAbsIrr
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrrTransferAbsIrrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absIrrSub_map_of_irredOn_map_Fbar : ∀ {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {k k' : Type} [Field k] [Field k'] {r : ℕ}, 1 ≤ r → ∀ (rb : Γ →* GL (Fin r) k) (ι : k →+* Formalism.CyclotomicNorms.Fbar l), Formalism.CyclotomicNorms.IrredOn (mapRep ι rb) ⊤ → ∀ φ : k →+* k', AbsIrrSub (mapRep φ rb) ⊤ := by sorry
