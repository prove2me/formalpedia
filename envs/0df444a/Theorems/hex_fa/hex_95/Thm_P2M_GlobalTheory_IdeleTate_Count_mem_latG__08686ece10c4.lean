-- Prove2me | Theorems.hex_fa.hex_95.Thm_P2M_GlobalTheory_IdeleTate_Count_mem_latG__08686ece10c4
-- name    : P2M_GlobalTheory_IdeleTate_Count_mem_latG__08686ece10c4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:56:15.659534+00:00
-- url     : https://prove2.me/theorems/fa950b4b-7bcc-5f7e-8c6a-bac109283eee
-- title:
--   P2 M Global Theory Idele Tate Count mem lat G  08686ece10c4: P2 M Global Theory Idele Tate Count mem lat G  08686ece10c4
-- statement:
--   The P2 M Global Theory Idele Tate Count mem lat G  08686ece10c4 construction uses the P2 M Global Theory Idele Tate Count mem lat G  08686ece10c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummable.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummable.lean#L141-L143

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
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
noncomputable section
open GlobalTheory GlobalTheory.IdeleTate GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_IdeleTate_Count_mem_latG__08686ece10c4 {x : AE F E} : x ∈ latG F E ↔ x ∈ lat F E := by sorry

alias «GlobalTheory».«IdeleTate».«Count».«mem_latG'» := P2M_GlobalTheory_IdeleTate_Count_mem_latG__08686ece10c4
