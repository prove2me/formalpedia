-- Prove2me | Theorems.hex_f6.hex_ac.Thm_Formalism_L2_PT_eSer_eq_of_tied
-- name    : Formalism.L2.PT.eSer_eq_of_tied
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:09.017438+00:00
-- url     : https://prove2.me/theorems/f6ac70fa-d775-5741-9a23-812a1397ce07
-- title:
--   PT: e Ser eq of tied
-- statement:
--   The PT construction uses the e Ser eq of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L296-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L296-L300

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}

theorem Formalism.L2.PT.eSer_eq_of_tied (T : Formalism.L2.NormalizedTypesCompatibility D jE) (k : Fin 2) [Fact (D.host.g k).Prime]
    {L : LzData (D.host.g k)} (t : LzTieC (T.O k) L) (f : (ZMod (D.host.g k))[X]) :
    D.ntypes.eSer k f = ∑ τ : L.Irr D.R.r, if L.lab τ = f then L.idem τ else 0 := by sorry
