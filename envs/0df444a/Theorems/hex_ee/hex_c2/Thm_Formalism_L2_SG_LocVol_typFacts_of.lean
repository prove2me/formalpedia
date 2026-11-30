-- Prove2me | Theorems.hex_ee.hex_c2.Thm_Formalism_L2_SG_LocVol_typFacts_of
-- name    : Formalism.L2.SG.LocVol.typFacts_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:04:57.097612+00:00
-- url     : https://prove2.me/theorems/eec23b99-6ea0-4f5e-ba8d-33c5629a3ffc
-- title:
--   Loc Vol: typ Facts of
-- statement:
--   The Loc Vol construction uses the typ Facts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/LocVol.lean#L446-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/LocVol.lean#L446-L447

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVol
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Classical
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem Formalism.L2.SG.LocVol.typFacts_of (h1 : GSplitX X) (h2 : TCongX X u u') (h3 : KapX X u u') : TypFacts X u u' := by sorry
