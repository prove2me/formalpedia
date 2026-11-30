-- Prove2me | Theorems.hex_f8.hex_ba.Thm_GlobalTheory_UnitriSection_eich_unitary
-- name    : GlobalTheory.UnitriSection.eich_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:50:36.27784+00:00
-- url     : https://prove2.me/theorems/f8bae30a-42eb-4331-a922-7ab7049530d0
-- title:
--   Unitri Section: eich unitary
-- statement:
--   The Unitri Section construction uses the eich unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L61-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L61-L77

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)

theorem GlobalTheory.UnitriSection.eich_unitary (hs : ∀ a, s (s a) = a) (hJ : ∀ i j, s (J j i) = J i j) (u w : Fin n → A)
    (c : A) (huu : Formalism.UG.hform s J u u = 0) (huw : Formalism.UG.hform s J u w = 0)
    (hc : c + s c + Formalism.UG.hform s J w w = 0) :
    Formalism.UG.cT s (eich s J u w c) * J * eich s J u w c = J := by sorry
