-- Prove2me | Theorems.hex_e7.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_lenAt_eq
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.Len.lenAt_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:37.084147+00:00
-- url     : https://prove2.me/theorems/e7687f11-32d6-50e3-a0b3-94ed52224146
-- title:
--   Len: len At eq
-- statement:
--   The Len construction uses the len At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L240-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L240-L241

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]

theorem Formalism.L2.GlobalTheoryTheory.FamRec.Len.lenAt_eq (w : slopeLatticeData.FinPl K) (A B : Submodule (𝓞 K) V) :
    slopeLatticeData.lenAt w A B = (have := w.2.isPrime; slopeLatticeData.locLen w.1 (A ⧸ B.comap A.subtype)) := by sorry
