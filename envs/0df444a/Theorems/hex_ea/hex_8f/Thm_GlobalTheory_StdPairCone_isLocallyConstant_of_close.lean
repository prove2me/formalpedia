-- Prove2me | Theorems.hex_ea.hex_8f.Thm_GlobalTheory_StdPairCone_isLocallyConstant_of_close
-- name    : GlobalTheory.StdPairCone.isLocallyConstant_of_close
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:12.909295+00:00
-- url     : https://prove2.me/theorems/ea8fae79-6105-5640-962d-76eaa0eb9501
-- title:
--   Std Pair Cone: is Locally Constant of close
-- statement:
--   The Std Pair Cone construction uses the is Locally Constant of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantOfClose.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantOfClose.lean#L45-L58

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] measFvStd
attribute [local instance] borelFvStd
noncomputable section
open GlobalTheory GlobalTheory.StdPairCone
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.StdPairCone.isLocallyConstant_of_close {m n : ℕ} (s : kˣ) (f : Matrix (Fin m) (Fin n) k → ℂ)
    (hf : ∀ X Y : Matrix (Fin m) (Fin n) k, (∀ i j, valuation k (Y i j - X i j) ≤ valuation k (s : k)) → f Y = f X) :
    IsLocallyConstant f := by sorry
