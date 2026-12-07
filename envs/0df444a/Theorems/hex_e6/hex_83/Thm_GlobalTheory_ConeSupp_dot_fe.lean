-- Prove2me | Theorems.hex_e6.hex_83.Thm_GlobalTheory_ConeSupp_dot_fe
-- name    : GlobalTheory.ConeSupp.dot_fe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:10.061551+00:00
-- url     : https://prove2.me/theorems/e683ed59-f010-5ecb-b0a5-bc4f13ab6f6d
-- title:
--   Cone Supp: dot fe
-- statement:
--   The Cone Supp construction uses the dot fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenStabilizerIntegral.lean#L89-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenStabilizerIntegral.lean#L89-L103

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_5e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBlockVanishingStatement
import Definitions.hex_73.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSchrodingerLocallyTrivialStatement
import Definitions.hex_fe.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUnitarySchrodingerInvarianceStatement
import Definitions.hex_65.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerIntegral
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
open GlobalTheory GlobalTheory.ConeSupp

theorem GlobalTheory.ConeSupp.dot_fe {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (x : κ → AF F) (η : κ → FiniteAdeleRing (𝓞 F) F) :
    x ⬝ᵥ (fun i => pairA F 0 (η i)) = pairA F 0 ((fun i => (x i).2) ⬝ᵥ η) := by sorry
