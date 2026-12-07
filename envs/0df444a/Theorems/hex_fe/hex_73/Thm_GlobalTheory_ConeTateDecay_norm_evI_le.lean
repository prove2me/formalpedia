-- Prove2me | Theorems.hex_fe.hex_73.Thm_GlobalTheory_ConeTateDecay_norm_evI_le
-- name    : GlobalTheory.ConeTateDecay.norm_evI_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:46.424572+00:00
-- url     : https://prove2.me/theorems/fe7318d3-f21e-5e9e-a02f-41a4746497d6
-- title:
--   Cone Tate Decay: norm ev I le
-- statement:
--   The Cone Tate Decay construction uses the norm ev I le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleMatchedFold.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleMatchedFold.lean#L21-L25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_af.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedCompare
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedFold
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeTateDecay
open GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConeTateDecay.norm_evI_le {ι : Type} [Fintype ι] (x : ι → AF F) :
    ‖fun i => evI F (x i)‖ ≤ ∑ i, ∑ v : InfinitePlace F, ‖(x i).1 v‖ := by sorry
