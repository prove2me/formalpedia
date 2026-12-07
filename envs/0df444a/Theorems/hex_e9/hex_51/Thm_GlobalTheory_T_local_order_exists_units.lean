-- Prove2me | Theorems.hex_e9.hex_51.Thm_GlobalTheory_T_local_order_exists_units
-- name    : GlobalTheory.T.local_order_exists_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:24:13.179679+00:00
-- url     : https://prove2.me/theorems/e9515075-5dcd-59ae-899d-e45892ad200b
-- title:
--   T: local order exists units
-- statement:
--   The T construction uses the local order exists units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderExistsUnitsStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderExistsUnitsStatement.lean#L14-L15

import Mathlib
import Definitions.hex_ae.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnits
import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_6c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_order_exists_units : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (k : HeightOneSpectrum (𝓞 E) → ℤ), ∃ x : (Fv F v ⊗[F] E)ˣ, ∀ w ∈ Formalism.L2.Host.aboveF (L := E) F v, GlobalTheory.UnrTate.ordAt v w x = k w := by sorry
