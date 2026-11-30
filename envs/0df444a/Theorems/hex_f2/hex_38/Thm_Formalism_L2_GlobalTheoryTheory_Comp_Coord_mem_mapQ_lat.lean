-- Prove2me | Theorems.hex_f2.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_mem_mapQ_lat
-- name    : Formalism.L2.GlobalTheoryTheory.Comp.Coord.mem_mapQ_lat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:47:26.542724+00:00
-- url     : https://prove2.me/theorems/f2381d29-9146-5040-be60-09eb4d75c2f8
-- title:
--   Coord: mem map Q lat
-- statement:
--   The Coord construction uses the mem map Q lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean#L65-L74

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

theorem Formalism.L2.GlobalTheoryTheory.Comp.Coord.mem_mapQ_lat (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E)) (X : Submodule (𝓞 E) S.V) (y : S.V) :
    co y ∈ mapQ (K.Q co) (K.lat X) ↔ y ∈ X := by sorry
