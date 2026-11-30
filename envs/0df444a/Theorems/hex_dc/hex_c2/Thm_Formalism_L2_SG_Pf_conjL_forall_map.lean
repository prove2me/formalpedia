-- Prove2me | Theorems.hex_dc.hex_c2.Thm_Formalism_L2_SG_Pf_conjL_forall_map
-- name    : Formalism.L2.SG.Pf.conjL_forall_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:05.9003+00:00
-- url     : https://prove2.me/theorems/dcc201e1-7a95-5825-96e5-caebfecc315d
-- title:
--   Pf: conj L forall map
-- statement:
--   The Pf construction uses the conj L forall map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L364-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L364-L375

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T T' : E}

theorem Formalism.L2.SG.Pf.conjL_forall_map (Y : S.V →ₗ[E] S.V) (U W : Submodule E S.V) :
    (∀ x ∈ U.map (β : S.V →ₗ[E] S.V), conjL β Y x ∈ W.map (β : S.V →ₗ[E] S.V)) ↔
      ∀ y ∈ U, Y y ∈ W := by sorry
