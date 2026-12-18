-- Prove2me | Theorems.hex_e6.hex_93.Thm_GlobalTheory_ElemAtStates_elem_all
-- name    : GlobalTheory.ElemAtStates.elem_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:32:55.880498+00:00
-- url     : https://prove2.me/theorems/e693d5da-7064-5f69-b992-20978d0c352e
-- title:
--   Elem At States: elem all
-- statement:
--   The Elem At States construction uses the elem all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayPrimeHostIntegral.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayPrimeHostIntegral.lean#L26-L34

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarMemIntegralLatticeStatement
import Definitions.hex_25.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentIntegralValuedStatement
import Definitions.hex_e3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AuxiliaryPlacesSplitStatement
import Definitions.hex_f7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationFixedLatticeStatement
import Definitions.hex_ce.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersEmbeddingFixedStatement
import Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormElementCongruenceStatement
import Definitions.hex_da.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRayPrimeOfNormIntegerCongruentOneStatement
import Definitions.hex_9a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimeHostIntegral
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open GlobalTheory GlobalTheory.ElemAtStates

theorem GlobalTheory.ElemAtStates.elem_all : PrN → AllSt fun _ _ _ _ _ _ x => Elem (Dof x) ∧ ValLL0 (Dof x) (cfOf x) ∧ (Function.Injective (Dof x).what₂.OtoLL ∧ ∃ F : Subfield (Dof x).what₂.LL, ∀ y, y ∈ (Dof x).what₂.OtoLL.range ↔ y ∈ F ∧ IsIntegral ℤ y) ∧ ∃ (h : HostTied (Dof x)) (jE : (Dof x).host.E →+* Qb), (∀ y, jE y = h.fr.j y) ∧ ∀ k, IsRayPrime (GlobalTheory.HeightCounting.KQbar (Dof x) jE) ((Dof x).host.QS * (Dof x).host.q * (Dof x).host.d) ((Dof x).host.g k) := by sorry
