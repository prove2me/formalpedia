-- Prove2me | Theorems.hex_f1.hex_d5.Thm_GlobalTheory_NearLowerCompare_lamX_isLattice
-- name    : GlobalTheory.NearLowerCompare.lamX_isLattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:02:25.461937+00:00
-- url     : https://prove2.me/theorems/f1d5886c-b37b-4469-9d27-a081376b4cd5
-- title:
--   Near Lower Compare: lam X is Lattice
-- statement:
--   The Near Lower Compare construction uses the lam X is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NearTrivialPointwise.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NearTrivialPointwise.lean#L25-L39

import Mathlib
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NearLowerCompare
open Formalism.MainNotions.S GlobalTheory.Count Formalism.HN
variable (I : AutInst)

theorem GlobalTheory.NearLowerCompare.lamX_isLattice (x : I.GA) : Submodule.IsLattice I.E (lamX I x) := by sorry
