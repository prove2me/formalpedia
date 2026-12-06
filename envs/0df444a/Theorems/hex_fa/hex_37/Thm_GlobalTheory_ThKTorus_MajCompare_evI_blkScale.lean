-- Prove2me | Theorems.hex_fa.hex_37.Thm_GlobalTheory_ThKTorus_MajCompare_evI_blkScale
-- name    : GlobalTheory.ThKTorus.MajCompare.evI_blkScale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:33:44.719528+00:00
-- url     : https://prove2.me/theorems/fa37bf37-8197-5270-98bb-c7aa81514aa8
-- title:
--   Maj Compare: ev I blk Scale
-- statement:
--   The Maj Compare construction uses the ev I blk Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledNormDecay.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledNormDecay.lean#L39-L49

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledNormDecay
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.MajCompare

theorem GlobalTheory.ThKTorus.MajCompare.evI_blkScale (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ}
    (blk : Fin q → Finset κ) (t : Fin q → ℝ) (ξ : κ → F) (j : κ) :
    evI F (blkScale blk t (fun j => algebraMap F (AF F) (ξ j)) j) =
      (∏ i, if j ∈ blk i then t i else 1) • mixedEmbedding F (ξ j) := by sorry
