-- Prove2me | Theorems.hex_fc.hex_2c.Thm_GlobalTheory_Cyc_FontW_lattice_nhds
-- name    : GlobalTheory.Cyc.FontW.lattice_nhds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:52:42.450615+00:00
-- url     : https://prove2.me/theorems/fc2cbae3-c2ae-4d0d-97f0-a2d84c19edea
-- title:
--   Font W: lattice nhds
-- statement:
--   The Font W construction uses the lattice nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeNhds.lean#L141-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeNhds.lean#L141-L161

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW

theorem GlobalTheory.Cyc.FontW.lattice_nhds {F O V : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [CommRing O] [Algebra O F] [AddCommGroup V] [Module F V] [Module O V] [IsScalarTower O F V]
    [TopologicalSpace V] [IsModuleTopology F V] (T : Submodule O V) (fg : T.FG)
    (hspan : Submodule.span F (T : Set V) = ⊤) (u : ℕ)
    (hu : {x : F | ∃ o : O, x = u • algebraMap O F o} ∈ 𝓝 0) :
    {v : V | ∃ t ∈ T, v = u • t} ∈ 𝓝 0 := by sorry
