-- Prove2me | Theorems.hex_fb.hex_a9.Thm_GlobalTheory_ArchDecay_sub_archIn_apply
-- name    : GlobalTheory.ArchDecay.sub_archIn_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:13.287566+00:00
-- url     : https://prove2.me/theorems/fba93c8b-a76c-58f6-a5f2-bf4198dedb10
-- title:
--   Arch Decay: sub arch In apply
-- statement:
--   The Arch Decay construction uses the sub arch In apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSlabOpenUnitCubeHaarPosFinite.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSlabOpenUnitCubeHaarPosFinite.lean#L33-L43

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
import Definitions.hex_76.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSlabOpenUnitCubeHaarPosFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix ENNReal
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay
variable (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ]

theorem GlobalTheory.ArchDecay.sub_archIn_apply (w : κ → AF F) (i : κ) :
    (w - archIn F κ (archOut F κ w)) i = ((0 : Ainf F), (w i).2) := by sorry
