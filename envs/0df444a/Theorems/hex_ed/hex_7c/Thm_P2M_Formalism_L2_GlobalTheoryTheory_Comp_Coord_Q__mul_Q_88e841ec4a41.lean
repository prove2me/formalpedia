-- Prove2me | Theorems.hex_ed.hex_7c.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Comp_Coord_Q__mul_Q_88e841ec4a41
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Comp_Coord_Q__mul_Q_88e841ec4a41
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:57:23.831292+00:00
-- url     : https://prove2.me/theorems/ed7ce1ba-bc9d-50d3-b866-3703840ce7e8
-- title:
--   P2 M Formalism L2 Global Theory Theory Comp Coord Q  mul Q 88e841ec4a41: P2 M Formalism L2 Global Theory Theory Comp Coord Q  mul Q 88e841ec4a41
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Comp Coord Q  mul Q 88e841ec4a41 construction uses the P2 M Formalism L2 Global Theory Theory Comp Coord Q  mul Q 88e841ec4a41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean#L39-L45

import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E} {N : ℕ}

theorem P2M_Formalism_L2_GlobalTheoryTheory_Comp_Coord_Q__mul_Q_88e841ec4a41 (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E)) : K.Q' co * K.Q co = 1 := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Comp».«Coord».«Q'_mul_Q» := P2M_Formalism_L2_GlobalTheoryTheory_Comp_Coord_Q__mul_Q_88e841ec4a41
