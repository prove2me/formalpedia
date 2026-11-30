-- Prove2me | Theorems.hex_ff.hex_c6.Thm_GlobalTheory_LocDec_denseRange_of_isAlgClosed
-- name    : GlobalTheory.LocDec.denseRange_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:08:49.697738+00:00
-- url     : https://prove2.me/theorems/ffc678fc-0937-5284-9e5c-a55743ef40b8
-- title:
--   Loc Dec: dense Range of is Alg Closed
-- statement:
--   The Loc Dec construction uses the dense Range of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecompositionGroupLocalGaloisIso.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecompositionGroupLocalGaloisIso.lean#L14-L46

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocDec
open Polynomial

theorem GlobalTheory.LocDec.denseRange_of_isAlgClosed (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] (E Ω : Type) [Field E] [Algebra E K] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    (hE : DenseRange (algebraMap E K)) (ι : Ω →ₐ[E] AlgebraicClosure K) :
    letI : NormedField (AlgebraicClosure K) := spectralNorm.normedField K (AlgebraicClosure K)
    DenseRange ι := by sorry
