-- Prove2me | Theorems.hex_e9.hex_33.Thm_GlobalTheory_Mem_R3_GrpAt_pl_transfer
-- name    : GlobalTheory.Mem.R3.GrpAt.pl_transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:14:39.309013+00:00
-- url     : https://prove2.me/theorems/e9338574-a719-5ecd-9fe8-48a51dcb236d
-- title:
--   Grp At: pl transfer
-- statement:
--   The Grp At construction uses the pl transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesTransferAlongSameFiniteGroup.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesTransferAlongSameFiniteGroup.lean#L37-L41

import Mathlib
import Definitions.hex_39.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReplacementValuesBaseLevelTypePartsEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_d9.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesTransferAlongSameFiniteGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory.RealGeo GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Tr
variable {B : Base} {C : Cols B} {a b : Late B C} {px : PreX B.toPre} {I : ColIn B px} {hX : B.fields.Ok} {T : Top.TwDat B}
  {Wt : Set B.places.Pl}

theorem GlobalTheory.Mem.R3.GrpAt.pl_transfer (s : SameGrp a b) (h : GrpAt a.st I) :
    ∃ plg : (Σ k : Fin 2, b.D.nd.PlG k) ≃ (B.primes px).vGs,
      ∀ kv, ((plg kv).1 : Pl b.D.host.E) = b.D.naut.plGw kv.1 kv.2 ∧ I.C.P.Div kv.1 (plg kv).1 := by sorry
