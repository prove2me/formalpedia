-- Prove2me | Theorems.hex_ff.hex_d3.Thm_GlobalTheory_SumRepAdd_cont_sumRep
-- name    : GlobalTheory.SumRepAdd.cont_sumRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:48:26.717299+00:00
-- url     : https://prove2.me/theorems/ffd3243e-067d-5a07-827c-be3dd983fe46
-- title:
--   Sum Rep Add: cont sum Rep
-- statement:
--   The Sum Rep Add construction uses the cont sum Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamWeightDirectSum.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamWeightDirectSum.lean#L95-L105

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_7b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHostStatement
import Definitions.hex_11.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepDeRhamIffAndMultiplicityAddStatement
import Definitions.hex_61.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinitePlaceOverLOfHostEmbeddingQbarStatement
import Definitions.hex_1f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletionEmbeddingInducingHostEmbeddingStatement
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepSumRepAwayFromLHostStatement
import Definitions.hex_4a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLDirectSumPotSemistableStatement
import Definitions.hex_d4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbeddingStatement
import Definitions.hex_83.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightDirectSum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SumRepAdd
open Formalism.BasicNotions.Loc
variable {Γ : Type} [Group Γ] {k k' : Type} [CommRing k] [CommRing k'] {a b : ℕ}

theorem GlobalTheory.SumRepAdd.cont_sumRep [TopologicalSpace Γ] [TopologicalSpace k] (r₁ : Γ →* GL (Fin a) k) (r₂ : Γ →* GL (Fin b) k)
    (h₁ : Continuous fun g => ((r₁ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k))
    (h₂ : Continuous fun g => ((r₂ g : GL (Fin b) k) : Matrix (Fin b) (Fin b) k)) :
    Continuous fun g => ((Formalism.MainNotions.SumRepresentations.At.sumRep r₁ r₂ g : GL (Fin (a + b)) k) : Matrix (Fin (a + b)) (Fin (a + b)) k) := by sorry
