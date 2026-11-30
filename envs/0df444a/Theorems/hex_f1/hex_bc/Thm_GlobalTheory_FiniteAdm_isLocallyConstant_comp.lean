-- Prove2me | Theorems.hex_f1.hex_bc.Thm_GlobalTheory_FiniteAdm_isLocallyConstant_comp
-- name    : GlobalTheory.FiniteAdm.isLocallyConstant_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:35:47.180524+00:00
-- url     : https://prove2.me/theorems/f1bc4176-1587-58c8-bf7b-f37c6a1e4f72
-- title:
--   Finite Adm: is Locally Constant comp
-- statement:
--   The Finite Adm construction uses the is Locally Constant comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L118-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L118-L134

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
open GlobalTheory GlobalTheory.FiniteAdm
variable {LL O V : Type} [Field LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [TopologicalSpace V] [IsModuleTopology LL V]

theorem GlobalTheory.FiniteAdm.isLocallyConstant_comp {G N : Type} [TopologicalSpace G] [AddCommGroup N] [Module O N]
    (hO : IsOpen (Set.range (algebraMap O LL))) (T : Submodule O V) (hT : T.FG)
    (hs : Submodule.span LL (T : Set V) = ⊤) {c : O} (hc : algebraMap O LL c ≠ 0) (q : ↥T →ₗ[O] N)
    (hN : ∀ y : N, c • y = 0) (z : G → ↥T) (hz : Continuous fun g => (z g : V)) :
    IsLocallyConstant fun g => q (z g) := by sorry
